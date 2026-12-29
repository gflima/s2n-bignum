/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

public import Kraken.AArch64.OmniSemantics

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

end Bignum
