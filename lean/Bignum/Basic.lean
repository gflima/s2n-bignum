/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

public import Kraken.AArch64.Semantics

@[expose] public section

namespace Bignum

open Kraken.AArch64

/-- `MayChange rs d d'` holds iff `d'` can be obtained from `d` by
overwriting the registers `rs`, in order, with arbitrary values.  It is
the analogue of HOL Light's `MAYCHANGE`, i.e., the sequential composition
of `ASSIGNS r` for each `r` in `rs`. -/
def MayChange : List XReg → MachineData → MachineData → Prop
  | [], d, d' => d = d'
  | r :: rs, d, d' =>
    ∃ v, MayChange rs { d with regs := d.regs.setXReg r v } d'

end Bignum
