/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2021, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file RelationSchedule.cpp
 *
 * Implements method of precedence graph to build the precedence graph,
 * compute strongly connected components of the precedence graph, and
 * build the strongly connected component graph.
 *
 ***********************************************************************/

#include "ast/analysis/RelationSchedule.h"
#include "GraphUtils.h"
#include "ast/QualifiedName.h"
#include "ast/Relation.h"
#include "ast/TranslationUnit.h"
#include "ast/analysis/PrecedenceGraph.h"
#include "ast/analysis/SCCGraph.h"
#include "ast/analysis/TopologicallySortedSCCGraph.h"
#include <algorithm>
#include <cstddef>
#include <iterator>
#include <memory>
#include <set>

namespace souffle::ast::analysis {

void RelationScheduleAnalysisStep::print(std::ostream& os) const {
    os << "computed: ";
    for (const Relation* compRel : computed()) {
        os << compRel->getQualifiedName() << ", ";
    }
    os << "\nexpired: ";
    for (const Relation* compRel : expired()) {
        os << compRel->getQualifiedName() << ", ";
    }
    os << "\n";
    if (recursive()) {
        os << "recursive";
    } else {
        os << "not recursive";
    }
    os << "\n";
}

void RelationScheduleAnalysis::run(const TranslationUnit& translationUnit) {
    topsortSCCGraphAnalysis = &translationUnit.getAnalysis<TopologicallySortedSCCGraphAnalysis>();
    precedenceGraph = &translationUnit.getAnalysis<PrecedenceGraphAnalysis>();
    sccGraph = &translationUnit.getAnalysis<SCCGraphAnalysis>();

    const std::size_t numSCCs = sccGraph->getNumberOfSCCs();
    std::vector<RelationSet> relationExpirySchedule = computeRelationExpirySchedule();

    relationSchedule.clear();
    for (std::size_t i = 0; i < numSCCs; i++) {
        const auto scc = topsortSCCGraphAnalysis->order()[i];
        const RelationSet computedRelations = sccGraph->getInternalRelations(scc);
        relationSchedule.emplace_back(
                computedRelations, relationExpirySchedule[i], sccGraph->isRecursive(scc));
    }

    topsortSCCGraphAnalysis = nullptr;
    precedenceGraph = nullptr;
    sccGraph = nullptr;
}

std::vector<RelationSet> RelationScheduleAnalysis::computeRelationExpirySchedule() {
    std::size_t numSCCs = topsortSCCGraphAnalysis->order().size();
    std::vector<RelationSet> relationExpirySchedule(numSCCs);
    UnorderedRelationSet seen;

    // Iterate in reverse topological order; a relation expires at the last step
    // where it is referenced as a predecessor.
    for (std::size_t orderedSCC = 1; orderedSCC < numSCCs; orderedSCC++) {
        auto step = numSCCs - orderedSCC;
        auto scc = topsortSCCGraphAnalysis->order()[step];
        for (const Relation* r : sccGraph->getInternalRelations(scc)) {
            for (const Relation* predecessor : precedenceGraph->graph().predecessors(r)) {
                if (seen.insert(predecessor).second) {
                    relationExpirySchedule[step].insert(predecessor);
                }
            }
        }
    }

    return relationExpirySchedule;
}

void RelationScheduleAnalysis::print(std::ostream& os) const {
    os << "begin schedule\n";
    for (const RelationScheduleAnalysisStep& step : relationSchedule) {
        os << step;
    }
    os << "end schedule\n";
}

}  // namespace souffle::ast::analysis
