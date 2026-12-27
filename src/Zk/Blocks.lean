import Mathlib.Algebra.Module.Defs
import Zk.Circuit.Public
import Zk.Label

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [Module F G]
  [Module F H]

/-- What a circuit's setup adds for bundles: one block per wire, and blocks for the masks. -/
structure
  Blocks
    (G     : Type)
    (H     : Type)
    (wires : ℕ)
  where
    wire     : Fin wires → G
    mask     : Label → ℕ → G
    weighted : Label → H

/-- Victor's share of the bundle: the wire blocks mixed with the public values. -/
def
  Blocks.opened
    (blocks  : Blocks G H wires)
    (circuit : Circuit F gates wires)
  :
    G
  :=
    ∑ index, circuit.publics index • blocks.wire index
