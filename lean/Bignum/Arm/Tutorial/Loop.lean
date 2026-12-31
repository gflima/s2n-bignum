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
Sets `x0` to 20 by adding 2 to it ten times, counting the iterations in
`x1`, and returns to the caller.
-/
def loop : Program := include_aarch64 "../arm/tutorial/loop.S"

example : loop = ⸨prog|
  mov x1, xzr
  mov x0, xzr
loop:
  add x1, x1, #1
  add x0, x0, #2
  cmp x1, #10
  bne loop
  ret
⸩ := rfl

/-- Frame of `loop`: HOL Light's `MAYCHANGE [PC; X0; X1] ,,
MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`, without `PC` (see
`MayChange`) and `events` (which Kraken does not model). -/
abbrev LoopFrame : MachineData → MachineData → Prop :=
  MayChange [.X0, .X1] ,, MayChangeFlags

/-- Loop invariant at the loop head, with `k` iterations to go. -/
def LoopInv [WellFormedLayout loop] (d : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  st.pc = loop.toExecutable.addrOf 2 ∧ 0 < k ∧ k ≤ 10 ∧
  st.data.regs.X1.toNat = 10 - k ∧
  st.data.regs.X0.toNat = 2 * (10 - k) ∧
  st.data.regs.X30 = d.regs.X30 ∧
  LoopFrame d st.data

theorem loop_spec [WellFormedLayout loop] (ra : Int64) :
    CallSpec loop none ra
      (fun d => d.regs.X30.toBitVec = ra.toBitVec)
      fun d d' => d'.regs.getRegOrZr .X0 = 20 ∧ LoopFrame d d' := by
  -- As `ENSURES_WHILE_PAUP_TAC` in HOL Light: run the entrance up to
  -- the loop head, then apply Kraken's loop rule `tailrec_loop` with
  -- `LoopInv`.  HOL Light counts iterations up (`i`); the loop rule
  -- needs a decreasing measure, so we count down (`k = 10 - i`).  The
  -- split also keeps `d` intact: `kprologue` destructures it.
  intro d hlr
  refine eventually_trans _ (LoopInv d 10) _ _ ?_ ?_
  · -- Entrance: `mov x1, xzr; mov x0, xzr`.
    kprologue loop with d
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, by decide, Nat.le_refl _, ?_, ?_, rfl,
      _, ⟨_, _, rfl⟩, _, rfl⟩ <;> simp +zetaDelta
  · rintro st hst
    -- Overwriting `X0`, `X1` and the flags preserves `LoopFrame`.
    have loopFrame_upd {e : MachineData} (h : LoopFrame d e)
        (a b : UInt64) (f : StatusFlags) :
        LoopFrame d
          { e with
            regs := { e.regs with X0 := a, X1 := b }
            status := f } :=
      ((h.setXReg (r := .X0) (by simp) a.toBitVec).setXReg
        (r := .X1) (by simp) b.toBitVec).setStatus f
    refine tailrec_loop (LoopInv d) (fun _ st => st.pc = ra ∧
      st.data.regs.getRegOrZr .X0 = 20 ∧ LoopFrame d st.data)
      (· < ·) Nat.lt_wfRel.wf 10 hst ?_ (fun _ h => h)
    rintro k ⟨e, pc⟩ ⟨rfl, hk₀, hk₁, hx1, hx0, hx30, hfr⟩
    dsimp only at hx1 hx0 hx30 hfr
    have hx1' : e.regs.X1.toBitVec.toNat = 10 - k := hx1
    have hx0' : e.regs.X0.toBitVec.toNat = 2 * (10 - k) := hx0
    -- Body: `add x1, x1, #1; add x0, x0, #2; cmp x1, #10; bne loop`.
    sym => kstep; tactic =>
    refine effects_all_ite (fun hc => ?_) (fun hc => ?_)
    · -- Back edge taken: `x1 ≠ 10`, so `k ≠ 1`.
      simp +zetaDelta only [BitVec.extractLsb'_eq_self,
        BitVec.ofInt_int64ToInt, Int64.toBitVec_ofNat,
        BitVec.ofNat_eq_ofNat, BitVec.zero_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true, beq_eq_false_iff_ne, ne_eq] at hc
      have hk : k ≠ 1 := by bv_omega
      refine .done _ (.loop (k - 1) ⟨rfl, by omega, by omega, ?_, ?_, hx30,
        loopFrame_upd hfr _ _ _⟩ (by omega) fun _ h => h)
      all_goals
        simp +zetaDelta only [BitVec.extractLsb'_eq_self, UInt64.toNat,
          BitVec.ofInt_int64ToInt, Int64.toBitVec_ofNat]
        bv_omega
    · -- Loop exit: `x1 = 10`, so `k = 1`; then `ret`.
      simp +zetaDelta only [BitVec.extractLsb'_eq_self,
        BitVec.ofInt_int64ToInt, Int64.toBitVec_ofNat,
        BitVec.ofNat_eq_ofNat, BitVec.zero_eq, Bool.not_eq_eq_eq_not,
        Bool.not_false, beq_iff_eq] at hc
      have hk : k = 1 := by bv_omega
      sym => kstep; tactic =>
      refine .done _ (.break ⟨?_, ?_, loopFrame_upd hfr _ _ _⟩)
      · apply Int64.toBitVec_inj.mp
        simp +zetaDelta [hx30, hlr]
      · simp +zetaDelta only [BitVec.extractLsb'_eq_self,
          BitVec.ofInt_int64ToInt, Int64.toBitVec_ofNat]
        bv_omega

end Bignum.Arm.Tutorial
