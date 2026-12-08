/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2021, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file RecursiveClauses.cpp
 *
 * Compute the set of recursive clauses.
 *
 * A recursive clause is a clause of a rule R that depends directly or
 * transitively on that rule R.
 *
 ***********************************************************************/

#include "ast/analysis/RecursiveClauses.h"
#include "ast/Atom.h"
#include "ast/Clause.h"
#include "ast/Node.h"
#include "ast/Program.h"
#include "ast/Relation.h"
#include "ast/TranslationUnit.h"
#include "ast/utility/Utils.h"
#include "ast/utility/Visitor.h"
#include "souffle/utility/StreamUtil.h"

#include <algorithm>
#include <cstdint>
#include <functional>
#include <unordered_map>
#include <utility>
#include <vector>

namespace souffle::ast::analysis {

void RecursiveClausesAnalysis::run(const TranslationUnit& translationUnit) {
    Program& program = translationUnit.getProgram();

    // Map QualifiedName index -> dense node id [0..N)
    std::unordered_map<uint32_t, uint32_t> idMap;
    auto getId = [&](uint32_t qnIdx) -> uint32_t {
        auto [it, inserted] = idMap.emplace(qnIdx, static_cast<uint32_t>(idMap.size()));
        return it->second;
    };

    std::vector<std::vector<uint32_t>> adj;
    std::vector<std::pair<const Clause*, uint32_t>> clauses;
    std::vector<std::vector<uint32_t>> clauseUses;

    const auto& relInfo = program.getRelationInfo();
    idMap.reserve(relInfo.size() * 2);
    adj.reserve(relInfo.size());

    for (const auto& qninfo : relInfo) {
        const uint32_t head = getId(qninfo.first.getIndex());
        if (head >= adj.size()) {
            adj.resize(head + 1);
        }
        for (const auto& clause : qninfo.second.clauses) {
            std::vector<uint32_t> uses;
            for (const auto& atom : getBodyLiterals<Atom>(*clause)) {
                const uint32_t rhs = getId(atom->getQualifiedName().getIndex());
                if (rhs >= adj.size()) {
                    adj.resize(rhs + 1);
                }
                adj[head].push_back(rhs);
                uses.push_back(rhs);
            }
            if (!uses.empty()) {
                clauses.emplace_back(clause.get(), head);
                clauseUses.push_back(std::move(uses));
            }
        }
    }

    // Tarjan's SCC algorithm in O(V + E): a clause (head :- ..., rhs, ...) is recursive
    // iff head and rhs belong to the same SCC (since the edge head -> rhs exists).
    const uint32_t n = static_cast<uint32_t>(adj.size());
    std::vector<uint32_t> index(n, UINT32_MAX);
    std::vector<uint32_t> lowlink(n, 0);
    std::vector<uint32_t> sccId(n, UINT32_MAX);
    std::vector<uint8_t> onStack(n, 0);
    std::vector<uint32_t> stack;
    stack.reserve(n);
    uint32_t nextIndex = 0;
    uint32_t nextScc = 0;

    std::function<void(uint32_t)> strongConnect = [&](uint32_t v) {
        index[v] = lowlink[v] = nextIndex++;
        stack.push_back(v);
        onStack[v] = 1;
        for (uint32_t w : adj[v]) {
            if (index[w] == UINT32_MAX) {
                strongConnect(w);
                if (lowlink[w] < lowlink[v]) {
                    lowlink[v] = lowlink[w];
                }
            } else if (onStack[w]) {
                if (index[w] < lowlink[v]) {
                    lowlink[v] = index[w];
                }
            }
        }
        if (lowlink[v] == index[v]) {
            uint32_t cid = nextScc++;
            while (true) {
                uint32_t w = stack.back();
                stack.pop_back();
                onStack[w] = 0;
                sccId[w] = cid;
                if (w == v) {
                    break;
                }
            }
        }
    };

    for (uint32_t v = 0; v < n; ++v) {
        if (index[v] == UINT32_MAX) {
            strongConnect(v);
        }
    }

    for (std::size_t i = 0; i < clauses.size(); ++i) {
        const uint32_t headScc = sccId[clauses[i].second];
        for (uint32_t used : clauseUses[i]) {
            if (sccId[used] == headScc) {
                recursiveClauses.emplace(clauses[i].first);
                break;
            }
        }
    }
}

void RecursiveClausesAnalysis::print(std::ostream& os) const {
    os << recursiveClauses << std::endl;
}

}  // namespace souffle::ast::analysis
