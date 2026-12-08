/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2026, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file ram_transforms_test.cpp
 *
 * Tests RAM transformation passes (HoistConditions, ExpandFilter,
 * ReorderConditions, HoistAggregate).
 *
 ***********************************************************************/

#include "tests/test.h"

#include "AggregateOp.h"
#include "Global.h"
#include "RelationTag.h"
#include "ram/Aggregate.h"
#include "ram/Break.h"
#include "ram/Condition.h"
#include "ram/Conjunction.h"
#include "ram/Constraint.h"
#include "ram/EmptinessCheck.h"
#include "ram/ExistenceCheck.h"
#include "ram/Expression.h"
#include "ram/False.h"
#include "ram/Filter.h"
#include "ram/Insert.h"
#include "ram/IntrinsicAggregator.h"
#include "ram/Negation.h"
#include "ram/Operation.h"
#include "ram/Program.h"
#include "ram/Query.h"
#include "ram/Relation.h"
#include "ram/Scan.h"
#include "ram/Sequence.h"
#include "ram/SignedConstant.h"
#include "ram/TranslationUnit.h"
#include "ram/True.h"
#include "ram/TupleElement.h"
#include "ram/transform/ExpandFilter.h"
#include "ram/transform/HoistAggregate.h"
#include "ram/transform/HoistConditions.h"
#include "ram/transform/ReorderConditions.h"
#include "reports/DebugReport.h"
#include "reports/ErrorReport.h"
#include "souffle/BinaryConstraintOps.h"
#include "souffle/utility/MiscUtil.h"
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace souffle::ram::transform::test {

namespace {

Own<TranslationUnit> makeUnit(Global& glb, ErrorReport& err, DebugReport& dbg, Own<Operation> queryOp) {
    VecOwn<Relation> rels;
    rels.push_back(mk<Relation>("A", 2, 0, std::vector<std::string>{"x", "y"},
            std::vector<std::string>{"i", "i"}, RelationRepresentation::DEFAULT));
    rels.push_back(mk<Relation>("B", 2, 0, std::vector<std::string>{"x", "y"},
            std::vector<std::string>{"i", "i"}, RelationRepresentation::DEFAULT));
    rels.push_back(mk<Relation>("Out", 1, 0, std::vector<std::string>{"x"}, std::vector<std::string>{"i"},
            RelationRepresentation::DEFAULT));
    auto prog = mk<Program>(std::move(rels), mk<Sequence>(mk<Query>(std::move(queryOp))),
            std::map<std::string, Own<Statement>>{});
    return mk<TranslationUnit>(glb, std::move(prog), err, dbg);
}

Own<Operation> makeInsert(int tupleId = 0) {
    VecOwn<Expression> vals;
    vals.push_back(mk<TupleElement>(tupleId, 0));
    return mk<Insert>("Out", std::move(vals));
}

Own<Condition> eqTupleConst(int tupleId, int elem, RamSigned c) {
    return mk<Constraint>(BinaryConstraintOp::EQ, mk<TupleElement>(tupleId, elem), mk<SignedConstant>(c));
}

Own<Condition> eqConsts(RamSigned a, RamSigned b) {
    return mk<Constraint>(BinaryConstraintOp::EQ, mk<SignedConstant>(a), mk<SignedConstant>(b));
}

Own<Condition> makeExistCheck(const std::string& rel, RamSigned a, RamSigned b) {
    VecOwn<Expression> vals;
    vals.push_back(mk<SignedConstant>(a));
    vals.push_back(mk<SignedConstant>(b));
    return mk<ExistenceCheck>(rel, std::move(vals));
}

const Query& getMainQuery(const TranslationUnit& tu) {
    const auto& seq = asAssert<Sequence>(tu.getProgram().getMain());
    return asAssert<Query>(*seq.getStatements().front());
}

}  // namespace

TEST(RamTransforms, HoistConditionsAcrossBreak) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Scan(0) -> Break(true) -> Filter(t0.0 = 1) -> Insert
    // Filter at level 0 after a Break must hoist above Break right below Scan(0).
    auto op = mk<Scan>("A", 0,
            mk<Break>(mk<True>(), mk<Filter>(eqTupleConst(0, 0, 1), makeInsert(0))));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    HoistConditionsTransformer hoist;
    EXPECT_TRUE(hoist.apply(*tu));

    const auto& scan = asAssert<Scan>(getMainQuery(*tu).getOperation());
    const auto& filter = asAssert<Filter>(scan.getOperation());
    EXPECT_EQ(*eqTupleConst(0, 0, 1), filter.getCondition());
    const auto& brk = asAssert<Break>(filter.getOperation());
    EXPECT_TRUE(isA<Insert>(brk.getOperation()));

    // Second application must be a no-op.
    EXPECT_FALSE(hoist.apply(*tu));
}

TEST(RamTransforms, HoistConditionsRootAcrossBreak) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Query -> Break(true) -> Filter(1 = 1) -> Insert
    // Constant filter (level -1) after Break must hoist to Query root above Break.
    auto op = mk<Break>(mk<True>(), mk<Filter>(eqConsts(1, 1), makeInsert(0)));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    HoistConditionsTransformer hoist;
    EXPECT_TRUE(hoist.apply(*tu));

    const auto& filter = asAssert<Filter>(getMainQuery(*tu).getOperation());
    EXPECT_EQ(*eqConsts(1, 1), filter.getCondition());
    const auto& brk = asAssert<Break>(filter.getOperation());
    EXPECT_TRUE(isA<Insert>(brk.getOperation()));

    EXPECT_FALSE(hoist.apply(*tu));
}

TEST(RamTransforms, HoistConditionsMergeAndOrder) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Scan(0) -> Filter(c1, lvl 0) -> Scan(1) -> Filter(c2, lvl 0) -> Filter(c3, lvl -1) -> Insert
    auto c1 = eqTupleConst(0, 0, 10);
    auto c2 = eqTupleConst(0, 1, 20);
    auto c3 = eqConsts(7, 7);
    auto op = mk<Scan>("A", 0,
            mk<Filter>(clone(c1),
                    mk<Scan>("B", 1,
                            mk<Filter>(clone(c2), mk<Filter>(clone(c3), makeInsert(0))))));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    HoistConditionsTransformer hoist;
    EXPECT_TRUE(hoist.apply(*tu));

    // Root gets Filter(c3), Scan(0) gets Filter(c1 AND c2), Scan(1) has Insert directly.
    const auto& rootFilter = asAssert<Filter>(getMainQuery(*tu).getOperation());
    EXPECT_EQ(*c3, rootFilter.getCondition());

    const auto& scan0 = asAssert<Scan>(rootFilter.getOperation());
    const auto& filter0 = asAssert<Filter>(scan0.getOperation());
    auto expectedMerged = mk<Conjunction>(clone(c1), clone(c2));
    EXPECT_EQ(*expectedMerged, filter0.getCondition());

    const auto& scan1 = asAssert<Scan>(filter0.getOperation());
    EXPECT_TRUE(isA<Insert>(scan1.getOperation()));

    // Idempotent on second run.
    EXPECT_FALSE(hoist.apply(*tu));
}

TEST(RamTransforms, HoistConditionsPreservesUnmatchedTarget) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Synthetic Filter referencing tupleId 5 when only Scan(0) exists must not be dropped.
    auto unmatched = eqTupleConst(5, 0, 42);
    auto op = mk<Scan>("A", 0, mk<Filter>(clone(unmatched), makeInsert(0)));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    HoistConditionsTransformer hoist;
    EXPECT_FALSE(hoist.apply(*tu));

    const auto& scan0 = asAssert<Scan>(getMainQuery(*tu).getOperation());
    const auto& filter = asAssert<Filter>(scan0.getOperation());
    EXPECT_EQ(*unmatched, filter.getCondition());
}

TEST(RamTransforms, ExpandFilterNestingOrder) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Filter((c0 AND c1) AND c2) -> expands into nested individual filters without conjunctions.
    auto c0 = eqTupleConst(0, 0, 1);
    auto c1 = eqTupleConst(0, 0, 2);
    auto c2 = eqTupleConst(0, 0, 3);
    auto conj = mk<Conjunction>(mk<Conjunction>(clone(c0), clone(c1)), clone(c2));
    auto op = mk<Scan>("A", 0, mk<Filter>(std::move(conj), makeInsert(0)));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    ExpandFilterTransformer expand;
    EXPECT_TRUE(expand.apply(*tu));

    const auto& scan0 = asAssert<Scan>(getMainQuery(*tu).getOperation());
    const auto& fOuter = asAssert<Filter>(scan0.getOperation());
    const auto& fMid = asAssert<Filter>(fOuter.getOperation());
    const auto& fInner = asAssert<Filter>(fMid.getOperation());
    EXPECT_TRUE(isA<Insert>(fInner.getOperation()));

    // Matches upstream toConjunctionList BFS order: [c2, c0, c1] wrapped inside-out -> outer=c1, mid=c0, inner=c2.
    EXPECT_EQ(*c1, fOuter.getCondition());
    EXPECT_EQ(*c0, fMid.getCondition());
    EXPECT_EQ(*c2, fInner.getCondition());

    EXPECT_FALSE(expand.apply(*tu));
}

TEST(RamTransforms, ReorderConditionsLeftAssocOrdering) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Left-associative ((Heavy1 AND Heavy2) AND Cheap):
    // BFS traversal yields [Cheap, Heavy1, Heavy2] which looks sorted, but evaluation order
    // is [Heavy1, Heavy2, Cheap] and MUST be reordered to ((Cheap AND Heavy1) AND Heavy2).
    auto cheap = eqConsts(1, 1);                      // complexity 0
    auto heavy1 = makeExistCheck("A", 1, 2);          // complexity 2
    auto heavy2 = makeExistCheck("B", 3, 4);          // complexity 2
    auto conj = mk<Conjunction>(mk<Conjunction>(clone(heavy1), clone(heavy2)), clone(cheap));

    auto op = mk<Filter>(std::move(conj), makeInsert(0));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    ReorderConditionsTransformer reorder;
    EXPECT_TRUE(reorder.apply(*tu));

    const auto& filter = asAssert<Filter>(getMainQuery(*tu).getOperation());
    auto expected = mk<Conjunction>(mk<Conjunction>(clone(cheap), clone(heavy1)), clone(heavy2));
    EXPECT_EQ(*expected, filter.getCondition());

    // Already sorted and left-associative -> idempotent.
    EXPECT_FALSE(reorder.apply(*tu));
}

TEST(RamTransforms, ReorderConditionsNormalisesRightAssoc) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Right-associative (Cheap AND (Med AND Heavy)) -> left-associative ((Cheap AND Med) AND Heavy).
    auto cheap = eqConsts(1, 1);                      // complexity 0
    auto med = mk<EmptinessCheck>("A");               // complexity 0 (or <= heavy)
    auto heavy = makeExistCheck("B", 1, 2);           // complexity 2
    auto conj = mk<Conjunction>(clone(cheap), mk<Conjunction>(clone(med), clone(heavy)));

    auto op = mk<Filter>(std::move(conj), makeInsert(0));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    ReorderConditionsTransformer reorder;
    EXPECT_TRUE(reorder.apply(*tu));

    const auto& filter = asAssert<Filter>(getMainQuery(*tu).getOperation());
    auto expected = mk<Conjunction>(mk<Conjunction>(clone(cheap), clone(med)), clone(heavy));
    EXPECT_EQ(*expected, filter.getCondition());
    EXPECT_FALSE(reorder.apply(*tu));
}

TEST(RamTransforms, ReorderConditionsInsideNegation) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Outer conjunction is already sorted, but its Negation leaf contains an unsorted Conjunction.
    auto cheap = eqConsts(1, 1);
    auto light = eqConsts(2, 2);
    auto heavy = makeExistCheck("A", 1, 2);
    auto innerUnsorted = mk<Conjunction>(clone(heavy), clone(light));
    auto outer = mk<Conjunction>(clone(cheap), mk<Negation>(std::move(innerUnsorted)));

    auto op = mk<Filter>(std::move(outer), makeInsert(0));
    auto tu = makeUnit(glb, err, dbg, std::move(op));

    ReorderConditionsTransformer reorder;
    EXPECT_TRUE(reorder.apply(*tu));

    const auto& filter = asAssert<Filter>(getMainQuery(*tu).getOperation());
    auto expected = mk<Conjunction>(
            clone(cheap), mk<Negation>(mk<Conjunction>(clone(light), clone(heavy))));
    EXPECT_EQ(*expected, filter.getCondition());
    EXPECT_FALSE(reorder.apply(*tu));
}

TEST(RamTransforms, HoistAggregateFastPathAndHoisting) {
    Global glb;
    ErrorReport err;
    DebugReport dbg(glb);

    // Fast path: query with no Aggregate returns false immediately.
    {
        auto op = mk<Scan>("A", 0, makeInsert(0));
        auto tu = makeUnit(glb, err, dbg, std::move(op));
        HoistAggregateTransformer hoistAgg;
        EXPECT_FALSE(hoistAgg.apply(*tu));
    }

    // Data-independent aggregate under Filter hoists to outermost level.
    {
        auto agg = mk<Aggregate>(makeInsert(0), mk<IntrinsicAggregator>(AggregateOp::COUNT), "B",
                mk<SignedConstant>(0), mk<True>(), 0);
        auto op = mk<Filter>(eqConsts(1, 1), std::move(agg));
        auto tu = makeUnit(glb, err, dbg, std::move(op));

        HoistAggregateTransformer hoistAgg;
        EXPECT_TRUE(hoistAgg.apply(*tu));

        const auto& outerAgg = asAssert<Aggregate>(getMainQuery(*tu).getOperation());
        EXPECT_TRUE(isA<Filter>(outerAgg.getOperation()));
    }

    // Data-dependent aggregate depending on Scan(0) nested inside Scan(1) hoists above Scan(1).
    {
        auto agg = mk<Aggregate>(makeInsert(0), mk<IntrinsicAggregator>(AggregateOp::COUNT), "B",
                mk<SignedConstant>(0), eqTupleConst(0, 0, 1), 2);
        auto op = mk<Scan>("A", 0, mk<Scan>("B", 1, std::move(agg)));
        auto tu = makeUnit(glb, err, dbg, std::move(op));

        HoistAggregateTransformer hoistAgg;
        EXPECT_TRUE(hoistAgg.apply(*tu));

        const auto& scan0 = asAssert<Scan>(getMainQuery(*tu).getOperation());
        const auto& hoistedAgg = asAssert<Aggregate>(scan0.getOperation());
        EXPECT_TRUE(isA<Scan>(hoistedAgg.getOperation()));
    }
}

}  // namespace souffle::ram::transform::test
