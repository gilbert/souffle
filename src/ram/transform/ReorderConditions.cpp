/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2018, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file ReorderConditions.cpp
 *
 ***********************************************************************/

#include "ram/transform/ReorderConditions.h"
#include "ram/Condition.h"
#include "ram/Conjunction.h"
#include "ram/Negation.h"
#include "ram/Node.h"
#include "ram/Operation.h"
#include "ram/Program.h"
#include "ram/Statement.h"
#include "ram/analysis/Complexity.h"
#include "ram/utility/NodeMapper.h"
#include "ram/utility/Utils.h"
#include "ram/utility/Visitor.h"
#include "souffle/utility/MiscUtil.h"
#include <algorithm>
#include <functional>
#include <memory>
#include <vector>

namespace souffle::ram::transform {

bool ReorderConditionsTransformer::transform(TranslationUnit& tu) {
    auto& rca = tu.getAnalysis<analysis::ComplexityAnalysis>();

    bool changed = false;
    forEachQueryMap(tu.getProgram(), [&](auto&& go, Own<Node> node) -> Own<Node> {
        if (const Conjunction* conj = as<Conjunction>(node)) {
            // Collect conjunctive terms in left-to-right DFS evaluation order.
            std::vector<const Condition*> terms;
            bool isLeftAssoc = true;
            bool hasNegation = false;
            {
                std::vector<const Condition*> stack;
                stack.push_back(conj);
                while (!stack.empty()) {
                    const Condition* cur = stack.back();
                    stack.pop_back();
                    if (const auto* c = as<Conjunction>(cur)) {
                        if (isA<Conjunction>(&c->getRHS())) {
                            isLeftAssoc = false;
                        }
                        stack.push_back(&c->getRHS());
                        stack.push_back(&c->getLHS());
                    } else {
                        if (isA<Negation>(cur)) {
                            hasNegation = true;
                        }
                        terms.push_back(cur);
                    }
                }
            }

            std::vector<std::pair<int, const Condition*>> scored;
            scored.reserve(terms.size());
            bool alreadySorted = true;
            int prev = 0;
            for (std::size_t i = 0; i < terms.size(); ++i) {
                int c = rca.getComplexity(terms[i]);
                if (i > 0 && c < prev) {
                    alreadySorted = false;
                }
                prev = c;
                scored.emplace_back(c, terms[i]);
            }

            if (!alreadySorted || !isLeftAssoc) {
                std::stable_sort(scored.begin(), scored.end(),
                        [](const auto& a, const auto& b) { return a.first < b.first; });
                Own<Condition> result;
                for (const auto& [_, term] : scored) {
                    if (result == nullptr) {
                        result = clone(term);
                    } else {
                        result = mk<Conjunction>(std::move(result), clone(term));
                    }
                }
                changed = true;
                node = std::move(result);
            }

            // Recurse into any Negation leaves inside this Conjunction without re-entering
            // the sub-Conjunction spine already flattened and ordered above.
            if (hasNegation) {
                node->apply(nodeMapper<Node>([&](auto&& walk, Own<Node> n) -> Own<Node> {
                    if (isA<Conjunction>(n)) {
                        n->apply(walk);
                    } else if (isA<Negation>(n)) {
                        n->apply(go);
                    }
                    return n;
                }));
            }
            return node;
        }
        if (isA<Expression>(node)) {
            return node;
        }

        node->apply(go);
        return node;
    });
    return changed;
}

}  // namespace souffle::ram::transform
