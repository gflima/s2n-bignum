/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Parser
public import Kraken.Tactics

open Kraken.AArch64

@[expose] public section

namespace Bignum

/-- `MayChange rs d d'` holds iff `d'` can be obtained from `d` by
overwriting the registers `rs`, in order, with arbitrary values.  It is
the analogue of HOL Light's `MAYCHANGE`, i.e., the sequential composition
of `ASSIGNS r` for each `r` in `rs`.

Unlike HOL Light's frames, which list `PC` (e.g. `MAYCHANGE [PC; X2]`),
`MayChange` never mentions the PC: `MachineData` does not contain it, and
Kraken's `FragmentSpec` and `CallSpec` fix the final PC themselves. -/
def MayChange : List XReg → MachineData → MachineData → Prop
  | [], d, d' => d = d'
  | r :: rs, d, d' =>
    ∃ v, MayChange rs { d with regs := d.regs.setXReg r v } d'

/-- `MayChangeFlags d d'` holds iff `d'` is `d` with arbitrary status
flags.  It is the analogue of HOL Light's `MAYCHANGE SOME_FLAGS`, where
`SOME_FLAGS` lists all four flags `NF`, `ZF`, `CF` and `VF`. -/
def MayChangeFlags (d d' : MachineData) : Prop :=
  ∃ f, { d with status := f } = d'

/-- Sequential composition of relations: HOL Light's `,,`. -/
def Seq {α : Type} (R S : α → α → Prop) (a c : α) : Prop :=
  ∃ b, R a b ∧ S b c

@[inherit_doc] infixl:56 " ,, " => Seq

end Bignum
