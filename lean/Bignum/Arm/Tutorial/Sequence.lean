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
Computes `x1 := (x1 + x0) * 2`, also clobbering `x2` and `x3`.
-/
def sequence : Program := include_aarch64 "../arm/tutorial/sequence.S"

example : sequence = ⸨prog|
  add x1, x1, x0
  add x2, x2, x0
  mov x3, #2
  mul x1, x1, x3
⸩ := rfl

/-! As in HOL Light, the proof splits `sequence` into two chunks, proves
a spec for each, and composes them. -/

def sequence₁ : Program := ⸨prog|
  add x1, x1, x0
  add x2, x2, x0
⸩

def sequence₂ : Program := ⸨prog|
  mov x3, #2
  mul x1, x1, x3
⸩

theorem sequence_eq : sequence = sequence₁ ++ sequence₂ := rfl

theorem sequence₁_spec [WellFormedLayout sequence₁] :
    FragmentSpec sequence₁ (fun _ => True) fun d d' =>
      d'.regs.getRegOrZr .X1 =
        d.regs.getRegOrZr .X0 + d.regs.getRegOrZr .X1 ∧
      MayChange [.X1, .X2] d d' := by
  intro d _
  kprologue sequence₁ with d
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩; grind; exact ⟨_, _, rfl⟩

theorem sequence₂_spec [WellFormedLayout sequence₂] :
    FragmentSpec sequence₂ (fun _ => True) fun d d' =>
      d'.regs.getRegOrZr .X1 = d.regs.getRegOrZr .X1 * 2 ∧
      MayChange [.X1, .X3] d d' := by
  intro d _
  kprologue sequence₂ with d
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩; grind; exact ⟨_, _, rfl⟩

-- HOL Light's precondition also has `read X2 s = word c`, but `c` is
-- unconstrained there, so the conjunct is dropped.
theorem sequence_spec [layout : WellFormedLayout sequence] :
    FragmentSpec sequence (fun _ => True) fun d d' =>
      d'.regs.getRegOrZr .X1 =
        (d.regs.getRegOrZr .X0 + d.regs.getRegOrZr .X1) * 2 ∧
      MayChange [.X1, .X2, .X3] d d' :=
  FragmentSpec.append (p₁ := sequence₁) (p₂ := sequence₂)
    (layout := sequence_eq ▸ layout) sequence₁_spec sequence₂_spec
    (hpost := fun _ _ _ _ ⟨h₁, f₁⟩ ⟨h₂, f₂⟩ =>
      ⟨by grind, (f₁.mono (by simp)).comp (by simp) f₂⟩)

end Bignum.Arm.Tutorial
