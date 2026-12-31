/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

public import Bignum.Basic

open Kraken.AArch64

@[expose] public section

namespace Bignum

/-- Split a symbolic conditional branch into its two outcomes.

The same result appears in Kraken as `Examples.P256Beeu.effects_all_ite`
(`Kraken/AArch64/Examples/P256Beeu/Proof.lean`), but it is private to
that module, so it cannot be imported. -/
theorem effects_all_ite {post : MachineState → Prop} {c : Bool}
    {e₁ e₂ : Effects} (ht : c = true → e₁.All post)
    (hf : c = false → e₂.All post) :
    (if c = true then e₁ else e₂).All post :=
  match c with | true => ht rfl | false => hf rfl

/-- The carry flag of `a - b`, as Kraken computes it (no borrow, i.e.,
the integer difference of the unsigned values is representable), holds
iff `b ≤ a` (unsigned). -/
theorem carry_iff (a b : BitVec 64) :
    (((a - b).toNat : Int) = a.toNat - b.toNat) ↔ b ≤ a := by
  rw [BitVec.le_def, BitVec.toNat_sub]; omega

/-- The PC after `ret` (or `br`/`blr`) is `ra` when the register it
jumps through holds `ra`; Kraken converts the register to the PC with
`Int64.ofInt (….signed)`. -/
theorem ret_pc {x : UInt64} {ra : Int64} (h : x.toBitVec = ra.toBitVec) :
    Int64.ofInt (BitVec.extractLsb' 0 64 x.toBitVec).toInt = ra := by
  apply Int64.toBitVec_inj.mp
  simp [h]

/-- Writes to distinct registers commute. -/
theorem setXReg_comm {s : Reg64s} {r r' : XReg} (h : r ≠ r')
    (v v' : BitVec 64) :
    (s.setXReg r v).setXReg r' v' = (s.setXReg r' v').setXReg r v := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- A second write to a register overrides the first. -/
theorem setXReg_setXReg (s : Reg64s) (r : XReg) (v v' : BitVec 64) :
    (s.setXReg r v).setXReg r v' = s.setXReg r v' := by
  cases r <;> rfl

/-- Writing the same value to a register outside `rs` on both sides
preserves `MayChange rs`. -/
theorem MayChange.setXReg_of_not_mem {rs : List XReg} {r : XReg}
    {d e : MachineData} (h : MayChange rs d e) (hr : r ∉ rs)
    (v : BitVec 64) :
    MayChange rs { d with regs := d.regs.setXReg r v }
      { e with regs := e.regs.setXReg r v } := by
  induction rs generalizing d with
  | nil => cases h; rfl
  | cons r' rs ih =>
    obtain ⟨w, hw⟩ := h
    simp only [List.mem_cons, not_or] at hr
    refine ⟨w, ?_⟩
    have := ih hw hr.2
    rwa [setXReg_comm (Ne.symm hr.1)] at this

/-- Writing a register in `rs` preserves `MayChange rs`. -/
theorem MayChange.setXReg {rs : List XReg} {r : XReg} {d e : MachineData}
    (h : MayChange rs d e) (hr : r ∈ rs) (v : BitVec 64) :
    MayChange rs d { e with regs := e.regs.setXReg r v } := by
  induction rs generalizing d with
  | nil => cases hr
  | cons r' rs ih =>
    obtain ⟨w, hw⟩ := h
    by_cases hm : r ∈ rs
    · exact ⟨w, ih hw hm⟩
    · obtain rfl : r = r' := by simpa [hm] using hr
      refine ⟨v, ?_⟩
      have := hw.setXReg_of_not_mem hm v
      rwa [setXReg_setXReg] at this

/-- Writing a register's current value leaves it unchanged. -/
theorem setXReg_getXReg (s : Reg64s) (r : XReg) :
    s.setXReg r (s.getXReg r).toBitVec = s := by
  cases r <;> rfl

/-- Every state is related to itself by `MayChange rs`. -/
theorem MayChange.refl (rs : List XReg) (d : MachineData) :
    MayChange rs d d := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    refine ⟨(d.regs.getXReg r).toBitVec, ?_⟩
    rw [setXReg_getXReg]
    exact ih d

/-- Following `MayChange rs'` by `MayChange rs`, with `rs ⊆ rs'`, gives
`MayChange rs'`. -/
theorem MayChange.comp {rs rs' : List XReg} {d e f : MachineData}
    (h₁ : MayChange rs' d e) (hsub : rs ⊆ rs') (h₂ : MayChange rs e f) :
    MayChange rs' d f := by
  induction rs generalizing e with
  | nil => cases h₂; exact h₁
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := h₂
    exact ih (h₁.setXReg (hsub (List.mem_cons_self ..)) w)
      (fun _ h => hsub (List.mem_cons_of_mem _ h)) hw

/-- `MayChange rs` is transitive. -/
theorem MayChange.trans {rs : List XReg} {d e f : MachineData}
    (h₁ : MayChange rs d e) (h₂ : MayChange rs e f) : MayChange rs d f :=
  h₁.comp (List.Subset.refl _) h₂

/-- `MayChange rs` grows with `rs`. -/
theorem MayChange.mono {rs rs' : List XReg} {d e : MachineData}
    (h : MayChange rs d e) (hsub : rs ⊆ rs') : MayChange rs' d e :=
  (MayChange.refl rs' d).comp hsub h

/-- Writing a register in `rs` preserves `MayChange rs ,, MayChangeFlags`.
-/
theorem Seq.setXReg {rs : List XReg} {r : XReg} {d e : MachineData}
    (h : (MayChange rs ,, MayChangeFlags) d e) (hr : r ∈ rs)
    (v : BitVec 64) :
    (MayChange rs ,, MayChangeFlags) d
      { e with regs := e.regs.setXReg r v } := by
  obtain ⟨e₁, h₁, f, rfl⟩ := h
  exact ⟨_, h₁.setXReg hr v, f, rfl⟩

/-- Writing the flags preserves `MayChange rs ,, MayChangeFlags`. -/
theorem Seq.setStatus {rs : List XReg} {d e : MachineData}
    (h : (MayChange rs ,, MayChangeFlags) d e) (f : StatusFlags) :
    (MayChange rs ,, MayChangeFlags) d { e with status := f } := by
  obtain ⟨e₁, h₁, _, rfl⟩ := h
  exact ⟨e₁, h₁, f, rfl⟩

end Bignum
