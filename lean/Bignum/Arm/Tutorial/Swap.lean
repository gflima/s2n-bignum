/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics
import Bignum.Basic

namespace Bignum.Arm.Tutorial

open Kraken (WellFormedLayout)
open Kraken.AArch64

/-
```
eor x0, x0, x1
eor x1, x0, x1
eor x0, x0, x1
```
-/
def swap : Program := include_aarch64 "../arm/tutorial/swap.S"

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
