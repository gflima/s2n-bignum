/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

import Bignum.Basic
import Bignum.Lemmas

open Kraken (WellFormedLayout)
open Kraken.AArch64

namespace Bignum.Arm.Tutorial

/--
Copies `max x1 x2` (unsigned) to `x0` and returns to the caller.
-/
def branch : Program := include_aarch64 "../arm/tutorial/branch.S"

example : branch = ⸨prog|
  cmp x1, x2
  b.hi BB2
  mov x0, x2
  ret
BB2:
  mov x0, x1
  ret
⸩ := rfl

-- `branch` exits through `ret`, not by falling off its end, so we use
-- `CallSpec` instead of `FragmentSpec`: the final PC is the return
-- address `ra` (HOL Light's `pcret`), which `X30` must hold on entry.
-- HOL Light's frame also has `MAYCHANGE [events]`, which is dropped
-- since Kraken does not model events (see the note at the end).
theorem branch_spec [WellFormedLayout branch] (ra : Int64) :
    CallSpec branch none ra
      (fun d => d.regs.X30.toBitVec = ra.toBitVec)
      fun d d' =>
        d'.regs.getRegOrZr .X0 =
          max (d.regs.getRegOrZr .X1) (d.regs.getRegOrZr .X2) ∧
        (MayChange [.X0] ,, MayChangeFlags) d d' := by
  intro d hlr
  kprologue branch with d
  sym => kstep; tactic =>
  -- Case split on the `b.hi` condition, i.e., carry set and zero clear.
  refine effects_all_ite (fun hc => ?_) (fun hc => ?_) <;>
    simp +zetaDelta only [BitVec.extractLsb'_eq_self, Int64.toInt_zero,
      Int.toNat_zero, BitVec.shiftLeft_zero] at hc hlr
  · -- Branch taken: `X2 < X1`.
    simp only [Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne,
      Bool.not_eq_eq_eq_not, Bool.not_true, carry_iff] at hc
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ?_, _, ⟨_, rfl⟩, _, rfl⟩
    · apply Int64.toBitVec_inj.mp
      simp +zetaDelta [hlr]
    · simp +zetaDelta only [BitVec.extractLsb'_eq_self, Int64.toInt_zero,
        Int.toNat_zero, BitVec.shiftLeft_zero, BitVec.zero_or,
        BitVec.max_def]
      split <;> bv_omega
  · -- Branch not taken: `X1 ≤ X2`.
    simp only [beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_false,
      Bool.and_eq_false_imp, carry_iff, Decidable.imp_iff_not_or,
      BitVec.zero_eq] at hc
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ?_, _, ⟨_, rfl⟩, _, rfl⟩
    · apply Int64.toBitVec_inj.mp
      simp +zetaDelta [hlr]
    · simp +zetaDelta only [BitVec.extractLsb'_eq_self, Int64.toInt_zero,
        Int.toNat_zero, BitVec.shiftLeft_zero, BitVec.zero_or,
        BitVec.max_def]
      split <;> bv_omega

/-
`branch.ml` also proves `BRANCH_NEXT_EVENT`: running `b.eq .+4` appends
`EventJump (word pc, word (pc + 4), z)` to the `events` component of the
state, where `z` is the value of `ZF`.  This theorem is not ported, since
Kraken's machine state has no `events` component: it models neither
these observable microarchitectural events nor `MAYCHANGE [events]`.
See `QUESTIONS.md`.
-/

end Bignum.Arm.Tutorial
