/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

import Lake
open Lake DSL

package liftedCongruence where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "25e572b8074098af3f09d4cb2a4231cbdc584534"

@[default_target]
lean_lib LiftedCongruence where
  roots := #[`LiftedCongruence, `AbcTwoNinths,
    `IntegerBoxClose,
    `IntegerBoxCoverage,
    `IntegerBoxP11,
    `IntegerBoxP13,
    `IntegerBoxP17,
    `IntegerBoxP5,
    `IntegerBoxP7,
    `IntegerBoxVerifier,
    `LiftedCongruence.TwoNormBound,
    `LiftedCongruence.TwoNormWitnesses]
  globs := #[.submodules `LiftedCongruence, .submodules `AbcTwoNinths,
    .one `IntegerBoxClose,
    .one `IntegerBoxCoverage,
    .one `IntegerBoxP11,
    .one `IntegerBoxP13,
    .one `IntegerBoxP17,
    .one `IntegerBoxP5,
    .one `IntegerBoxP7,
    .one `IntegerBoxVerifier,
    .one `LiftedCongruence.TwoNormBound,
    .one `LiftedCongruence.TwoNormWitnesses]

@[default_target]
lean_lib Solution where
  roots := #[`Solution, `SolutionAxioms]

lean_lib Challenge
