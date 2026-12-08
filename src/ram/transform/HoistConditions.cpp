/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2018, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file HoistConditions.cpp
 *
 ***********************************************************************/

#include "ram/transform/HoistConditions.h"
#include "ram/Condition.h"
#include "ram/NestedOperation.h"
#include "ram/Node.h"
#include "ram/Operation.h"
#include "ram/Program.h"
#include "ram/Statement.h"
#include "ram/utility/NodeMapper.h"
#include "ram/utility/Visitor.h"
#include "souffle/utility/ContainerUtil.h"
#include "souffle/utility/MiscUtil.h"
#include <algorithm>
#include <functional>
#include <memory>
#include <unordered_map>
#include <utility>
#include <vector>

namespace souffle::ram::transform {

bool HoistConditionsTransformer::hoistConditions(Program& program) {
    bool changed = false;

    auto addCondition = [](Own<Condition> condition, Own<Condition> c) -> Own<Condition> {
        if (condition == nullptr) {
            return c;
        } else {
            return mk<Conjunction>(std::move(condition), std::move(c));
        }
    };

    // Every Query's Operation spine is a linear chain of NestedOperations ending in a leaf Operation.
    // Scan the chain once to compute each Filter's level, check if any Filter needs moving or merging,
    // and if so unlink and rebuild the chain by moving Own<Operation> / Own<Condition> with zero cloning.
    forEachQuery(program, [&](Query& query) {
        constexpr int INVALID_TARGET = -2;
        std::vector<int> filterTargets;
        std::vector<int> seenTupleIds;
        bool needRewrite = false;
        int curScope = -1;
        int consecAtScope = 0;
        bool chainBroken = false;

        for (const Operation* op = &query.getOperation(); op != nullptr;) {
            if (const auto* f = as<Filter>(op)) {
                auto lvl = rla->getLevel(&f->getCondition());
                int target = lvl.has_value() ? static_cast<int>(*lvl) : -1;
                bool validTarget = (target == -1 || contains(seenTupleIds, target));
                filterTargets.push_back(validTarget ? target : INVALID_TARGET);
                if (validTarget && (target != curScope || chainBroken || ++consecAtScope >= 2)) {
                    needRewrite = true;
                }
            } else if (const auto* t = as<TupleOperation>(op)) {
                curScope = static_cast<int>(t->getTupleId());
                seenTupleIds.push_back(curScope);
                consecAtScope = 0;
                chainBroken = false;
            } else {
                // Non-filter, non-tuple op (e.g. Break) breaks top filter chain
                consecAtScope = 0;
                chainBroken = true;
            }
            if (const auto* nested = as<NestedOperation>(op)) {
                op = &nested->getOperation();
            } else {
                op = nullptr;
            }
        }

        if (!needRewrite) {
            return;
        }

        // Determine which target scopes have a filter moved into them or >= 2 filters to merge
        std::unordered_map<int, int> countPerTarget;
        std::unordered_map<int, bool> activeTarget;
        for (int t : filterTargets) {
            if (t != INVALID_TARGET) {
                countPerTarget[t]++;
            }
        }
        {
            std::size_t fi = 0;
            int scope = -1;
            bool broken = false;
            for (const Operation* op = &query.getOperation(); op != nullptr;) {
                if (isA<Filter>(op)) {
                    int target = filterTargets[fi++];
                    if (target != INVALID_TARGET &&
                            (target != scope || broken || countPerTarget[target] >= 2)) {
                        activeTarget[target] = true;
                    }
                } else if (const auto* t = as<TupleOperation>(op)) {
                    scope = static_cast<int>(t->getTupleId());
                    broken = false;
                } else {
                    broken = true;
                }
                if (const auto* nested = as<NestedOperation>(op)) {
                    op = &nested->getOperation();
                } else {
                    op = nullptr;
                }
            }
        }

        // Detach the linear Operation chain into a flat vector (zero cloning)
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

        // Pull active filters out of the chain, moving their conditions into buckets
        std::unordered_map<int, Own<Condition>> hoisted;
        std::vector<Own<Operation>> kept;
        kept.reserve(chain.size());
        std::size_t fi = 0;
        for (auto& op : chain) {
            if (auto* f = as<Filter>(op.get())) {
                int target = filterTargets[fi++];
                if (target != INVALID_TARGET && activeTarget[target]) {
                    changed = true;
                    hoisted[target] = addCondition(std::move(hoisted[target]), f->takeCondition());
                    continue;
                }
            }
            kept.push_back(std::move(op));
        }

        // Rebuild the chain from leaf to root, wrapping each active TupleOperation and root (-1)
        Own<Operation> rebuilt;
        for (auto it = kept.rbegin(); it != kept.rend(); ++it) {
            Own<Operation>& op = *it;
            if (auto* nested = as<NestedOperation>(op.get())) {
                if (auto* t = as<TupleOperation>(op.get())) {
                    int id = static_cast<int>(t->getTupleId());
                    auto hit = hoisted.find(id);
                    if (hit != hoisted.end() && hit->second != nullptr) {
                        changed = true;
                        rebuilt = mk<Filter>(std::move(hit->second), std::move(rebuilt));
                    }
                }
                nested->setOperation(std::move(rebuilt));
            }
            rebuilt = std::move(op);
        }

        auto rootHit = hoisted.find(-1);
        if (rootHit != hoisted.end() && rootHit->second != nullptr) {
            changed = true;
            rebuilt = mk<Filter>(std::move(rootHit->second), std::move(rebuilt));
        }
        query.setOperation(std::move(rebuilt));
    });
    return changed;
}

}  // namespace souffle::ram::transform
