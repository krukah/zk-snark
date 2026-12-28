import Zk.Blocks
import Zk.Encode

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

/-- The blocks hide the weights and the hidden point; the weighted blocks live in the second group only. -/
structure
  Blocks.Trusted
    (blocks  : Blocks G H wires)
    (base    : G)
    (paired  : H)
    (hidden  : F)
    (weight  : Four F)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
  :
    Prop
  where
    wire     : ∀ index, blocks.wire index =
      (weight .a * (column points fun gate => circuit.left gate index).eval hidden +
        weight .b * (column points fun gate => circuit.right gate index).eval hidden +
        weight .c * (column points fun gate => circuit.output gate index).eval hidden) • base
    mask     : ∀ label power, blocks.mask label power =
      (weight label * hidden ^ power * (vanishing points).eval hidden) • base
    weighted : ∀ label, blocks.weighted label = weight label • paired
