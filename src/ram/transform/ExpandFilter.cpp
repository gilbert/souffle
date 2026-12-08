/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2018, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file ExpandFilter.cpp
 *
 ***********************************************************************/

#include "ram/transform/ExpandFilter.h"
#include "ram/Node.h"
#include "ram/Operation.h"
#include "ram/Program.h"
#include "ram/Statement.h"
#include "ram/utility/NodeMapper.h"
#include "ram/utility/Utils.h"
#include "ram/utility/Visitor.h"
#include "souffle/utility/MiscUtil.h"
#include <functional>
#include <memory>
#include <utility>
#include <vector>

namespace souffle {
class Condition;

namespace ram::transform {

bool ExpandFilterTransformer::expandFilters(Program& program) {
    bool changed = false;
    forEachQuery(program, [&](Query& query) {
        bool hasConjFilter = false;
        for (const Operation* op = &query.getOperation(); op != nullptr;) {
            if (const auto* f = as<Filter>(op)) {
                if (isA<Conjunction>(f->getCondition())) {
                    hasConjFilter = true;
                    break;
                }
            }
            if (const auto* nested = as<NestedOperation>(op)) {
                op = &nested->getOperation();
            } else {
                op = nullptr;
            }
        }
        if (!hasConjFilter) {
            return;
        }

        // Unlink chain, expand Conjunction Filters in place with zero subtree cloning
        std::vector<Own<Operation>> chain;
        {
            Own<Operation> cur = query.takeOperation();
            while (cur != nullptr) {
                Own<Operation> next;
                if (auto* nested = as<NestedOperation>(cur.get())) {
                    next = nested->takeOperation();
                }
                chain.push_back(std::move(cur));
                cur = std::move(next);
            }
        }

        Own<Operation> rebuilt;
        for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
            Own<Operation>& op = *it;
            if (auto* f = as<Filter>(op.get())) {
                if (isA<Conjunction>(f->getCondition())) {
                    changed = true;
                    VecOwn<Condition> conditionList = toConjunctionList(&f->getCondition());
                    for (auto& cond : conditionList) {
                        rebuilt = mk<Filter>(std::move(cond), std::move(rebuilt));
                    }
                    continue;
                }
            }
            if (auto* nested = as<NestedOperation>(op.get())) {
                nested->setOperation(std::move(rebuilt));
            }
            rebuilt = std::move(op);
        }
        query.setOperation(std::move(rebuilt));
    });
    return changed;
}

}  // namespace ram::transform
}  // end of namespace souffle
