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
Stores `x0` in `x2`, computing it as `(x1 + x0) - x1`.
-/
def simple : Program := include_aarch64 "../arm/tutorial/simple.S"

example : simple = ⸨prog|
  add x2, x1, x0
  sub x2, x2, x1
⸩ := rfl

theorem simple_spec [WellFormedLayout simple] :
    FragmentSpec simple (fun _ => True) fun d d' =>
      d'.regs.getRegOrZr .X2 = d.regs.getRegOrZr .X0 ∧
      MayChange [.X2] d d' := by
  intro d _
  kprologue simple with d
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩; grind; exact ⟨_, rfl⟩

end Bignum.Arm.Tutorial
