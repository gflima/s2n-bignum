/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

import Bignum.Basic

open Kraken (WellFormedLayout)
open Kraken.AArch64

namespace Bignum.Arm.Tutorial

/--
Swaps `x0` and `x1` using three exclusive or's.
-/
def swap : Program := include_aarch64 "../arm/tutorial/swap.S"

example : swap = ⸨prog|
  eor x0, x0, x1
  eor x1, x0, x1
  eor x0, x0, x1
⸩ := rfl

theorem swap_spec [WellFormedLayout swap] :
    FragmentSpec swap (fun _ => True) fun d d' =>
      d'.regs.getRegOrZr .X0 = d.regs.getRegOrZr .X1 ∧
      d'.regs.getRegOrZr .X1 = d.regs.getRegOrZr .X0 ∧
      MayChange [.X0, .X1] d d' := by
  intro d _
  kprologue swap with d
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_, _, _, rfl⟩ <;> grind

end Bignum.Arm.Tutorial
