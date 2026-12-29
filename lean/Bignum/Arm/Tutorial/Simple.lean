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

def simple : Program := ⸨prog|
  add x2, x1, x0
  sub x2, x2, x1
⸩

theorem simple_spec [layout : WellFormedLayout simple] (d : MachineData) :
    Eventually (step1 simple.toExecutable)
      (fun s' =>
        s'.pc = simple.toExecutable.addrOf simple.length ∧
        s'.data.regs.getRegOrZr .X2 = d.regs.getRegOrZr .X0 ∧
        MayChange [.X2] d s'.data)
        ⟨d, layout.start⟩ := by
  kprologue simple with d
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩; grind; exact ⟨_, rfl⟩

end Bignum.Arm.Tutorial
