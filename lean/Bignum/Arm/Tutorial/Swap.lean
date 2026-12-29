/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

import Kraken
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser

import Bignum.Basic

namespace Bignum.Arm.Tutorial

open Kraken (Layout WellFormedLayout)
open Kraken.AArch64
open Kraken.AArch64.Parser

def swap : Program := ⸨prog|
  eor x0, x0, x1
  eor x1, x0, x1
  eor x0, x0, x1
⸩

theorem swap_spec [layout : WellFormedLayout swap] (d : MachineData) :
    Eventually (step1 swap.toExecutable)
      (fun s' =>
        s'.pc = swap.toExecutable.addrOf swap.length ∧
        s'.data.regs.getRegOrZr .X0 = d.regs.getRegOrZr .X1 ∧
        s'.data.regs.getRegOrZr .X1 = d.regs.getRegOrZr .X0 ∧
        MayChange [.X0, .X1] d s'.data)
        ⟨d, layout.start⟩ := by
  kprologue swap with d
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_, _, _, rfl⟩ <;> grind

end Bignum.Arm.Tutorial
