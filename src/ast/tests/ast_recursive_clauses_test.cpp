/*
 * Souffle - A Datalog Compiler
 * Copyright (c) 2021, The Souffle Developers. All rights reserved
 * Licensed under the Universal Permissive License v 1.0 as shown at:
 * - https://opensource.org/licenses/UPL
 * - <souffle root>/licenses/SOUFFLE-UPL.txt
 */

/************************************************************************
 *
 * @file ast_transformers_test.cpp
 *
 * Tests souffle's AST transformers.
 *
 ***********************************************************************/

#include "tests/test.h"

#include "ast/Relation.h"
#include "ast/analysis/RecursiveClauses.h"
#include "ast/analysis/RelationSchedule.h"
#include "parser/ParserDriver.h"
#include <map>
#include <set>
#include <string>

namespace souffle::ast::transform::test {
using namespace analysis;

TEST(RecursiveClauses, Simple) {
    Global glb;
    ErrorReport errorReport;
    DebugReport debugReport(glb);
    Own<TranslationUnit> tu = ParserDriver::parseTranslationUnit(glb,
            R"(
              .decl A(i:number, j:number)
              .decl B(b:number)
              .decl C(c:number)

              A(b,c) :- B(b), C(c).
              A(i,j) :- A(j,i).
              B(b) :- b = 1 ; b = 2.
              C(c) :- c = 4 ; c = -1.
            )",
            errorReport, debugReport);

    Program& prog = tu->getProgram();
    RecursiveClausesAnalysis& rec = tu->getAnalysis<RecursiveClausesAnalysis>();

    for (Clause* cl : prog.getClauses(QualifiedName::fromString("A"))) {
        if (toString(*cl) == "A(i,j) :- \n   A(j,i).") {
            EXPECT_TRUE(rec.recursive(cl));
        } else if (toString(*cl) == "A(b,c) :- \n   B(b),\n   C(c).") {
            EXPECT_FALSE(rec.recursive(cl));
        } else {
            EXPECT_TRUE(false);
        }
    }
    for (Clause* cl : prog.getClauses(QualifiedName::fromString("B"))) {
        EXPECT_FALSE(rec.recursive(cl));
    }
    for (Clause* cl : prog.getClauses(QualifiedName::fromString("C"))) {
        EXPECT_FALSE(rec.recursive(cl));
    }
}

TEST(RecursiveClauses, MutualRecursionEdgeCases) {
    Global glb;
    ErrorReport errorReport;
    DebugReport debugReport(glb);
    Own<TranslationUnit> tu = ParserDriver::parseTranslationUnit(glb,
            R"(
              .decl Base(x:number)
              .decl M1(x:number)
              .decl M2(x:number)
              .decl Exit(x:number)
              .decl Dup(x:number, y:number)
              .decl Neg(x:number)
              .decl ChainA(x:number)
              .decl ChainB(x:number)

              Base(1).
              M1(x) :- Base(x).
              M1(x) :- M2(x).
              M2(x) :- Base(x).
              M2(x) :- M1(x).
              Exit(x) :- M1(x), M2(x).
              Dup(x, y) :- Base(x), Base(y).
              Dup(x, y) :- Dup(x, z), Dup(z, y).
              Neg(x) :- Base(x), !Neg(x).
              ChainA(x) :- ChainB(x).
              ChainB(x) :- UnknownRel(x).
            )",
            errorReport, debugReport);

    Program& prog = tu->getProgram();
    RecursiveClausesAnalysis& rec = tu->getAnalysis<RecursiveClausesAnalysis>();

    auto checkRelation = [&](const char* relName, const std::map<std::string, bool>& expected) {
        auto clauses = prog.getClauses(QualifiedName::fromString(relName));
        EXPECT_EQ(expected.size(), clauses.size());
        for (Clause* cl : clauses) {
            std::string printed = toString(*cl);
            auto it = expected.find(printed);
            if (it == expected.end()) {
                EXPECT_EQ(std::string("<expected clause>"), printed);
            } else {
                EXPECT_EQ(it->second, rec.recursive(cl));
            }
        }
    };

    checkRelation("Base", {{"Base(1).", false}});
    checkRelation("M1", {
                                {"M1(x) :- \n   Base(x).", false},
                                {"M1(x) :- \n   M2(x).", true},
                        });
    checkRelation("M2", {
                                {"M2(x) :- \n   Base(x).", false},
                                {"M2(x) :- \n   M1(x).", true},
                        });
    checkRelation("Exit", {{"Exit(x) :- \n   M1(x),\n   M2(x).", false}});
    checkRelation("Dup", {
                                 {"Dup(x,y) :- \n   Base(x),\n   Base(y).", false},
                                 {"Dup(x,y) :- \n   Dup(x,z),\n   Dup(z,y).", true},
                         });
    // Negated body atom is not a positive Atom, so clause is not classified as recursive.
    checkRelation("Neg", {{"Neg(x) :- \n   Base(x),\n   !Neg(x).", false}});
    // DAG with reference to an undeclared relation must remain non-recursive.
    checkRelation("ChainA", {{"ChainA(x) :- \n   ChainB(x).", false}});
    checkRelation("ChainB", {{"ChainB(x) :- \n   UnknownRel(x).", false}});
}

TEST(RelationSchedule, ExpiryScheduleDAGAndSCCs) {
    Global glb;
    ErrorReport errorReport;
    DebugReport debugReport(glb);
    Own<TranslationUnit> tu = ParserDriver::parseTranslationUnit(glb,
            R"(
              .decl Root(x:number)
              .decl Left(x:number)
              .decl Right(x:number)
              .decl Join(x:number)
              .decl M1(x:number)
              .decl M2(x:number)
              .decl Final(x:number)

              Root(1).
              Left(x) :- Root(x).
              Right(x) :- Root(x).
              Join(x) :- Left(x), Right(x).
              M1(x) :- Join(x).
              M1(x) :- M2(x).
              M2(x) :- M1(x).
              Final(x) :- M1(x), Root(x).
            )",
            errorReport, debugReport);

    const auto& schedule = tu->getAnalysis<RelationScheduleAnalysis>().schedule();
    // 7 relations across 6 SCCs (M1 and M2 share one recursive SCC).
    EXPECT_EQ(6u, schedule.size());

    // Map each relation to the step index where it is computed and where it expires.
    std::map<std::string, std::size_t> computedStep;
    std::map<std::string, std::size_t> expiredStep;
    std::map<std::string, bool> stepRecursive;

    for (std::size_t i = 0; i < schedule.size(); ++i) {
        const auto& step = schedule[i];
        for (const Relation* rel : step.computed()) {
            std::string name = rel->getQualifiedName().toString();
            EXPECT_EQ(0u, computedStep.count(name));
            computedStep[name] = i;
            stepRecursive[name] = step.recursive();
        }
        for (const Relation* rel : step.expired()) {
            std::string name = rel->getQualifiedName().toString();
            // No relation may expire twice.
            EXPECT_EQ(0u, expiredStep.count(name));
            expiredStep[name] = i;
        }
    }

    // M1 and M2 share a single recursive SCC.
    EXPECT_EQ(computedStep["M1"], computedStep["M2"]);
    EXPECT_TRUE(stepRecursive["M1"]);
    EXPECT_FALSE(stepRecursive["Root"]);
    EXPECT_FALSE(stepRecursive["Final"]);

    // Root is used by Left, Right, and Final, so it must not expire until Final's step.
    EXPECT_EQ(computedStep["Final"], expiredStep["Root"]);
    // Left and Right are last used at Join's step.
    EXPECT_EQ(computedStep["Join"], expiredStep["Left"]);
    EXPECT_EQ(computedStep["Join"], expiredStep["Right"]);
    // Join is last used at the {M1, M2} SCC step.
    EXPECT_EQ(computedStep["M1"], expiredStep["Join"]);
    // M2 is only referenced inside its own SCC ({M1, M2}), so it expires at {M1, M2}'s step;
    // M1 is referenced by Final, so it expires at Final's step.
    EXPECT_EQ(computedStep["M1"], expiredStep["M2"]);
    EXPECT_EQ(computedStep["Final"], expiredStep["M1"]);
    // Final has no consumers so it never appears in expired().
    EXPECT_EQ(0u, expiredStep.count("Final"));
}
}  // namespace souffle::ast::transform::test
