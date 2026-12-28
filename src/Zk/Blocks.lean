import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Abel
import Zk.Circuit.Public

variable
  {F     : Type}
  {G     : Type}
  {H     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]
  [AddCommGroup G]
  [Module F G]

/-- What a circuit's setup adds for bundles: one block per wire, blocks for the masks, and the sealed weights. -/
structure
  Blocks
    (G     : Type)
    (H     : Type)
    (wires : ℕ)
  where
    wire     : Fin wires → G
    mask     : Three (ℕ → G)
    weighted : Three H

/-- Mix the wire blocks with one vector and the mask blocks with the masks. -/
def
  Blocks.mix
    (blocks : Blocks G H wires)
    (secret : Fin wires → F)
    (masks  : Three (Polynomial F))
  :
    G
  :=
    ∑ index, secret index • blocks.wire index +
      ∑ port, (masks port).sum fun power coeff => coeff • blocks.mask port power

/-- Peggy's bundle mixes only the private wires; Victor adds the public ones himself. -/
def
  Blocks.bundle
    (blocks  : Blocks G H wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Three (Polynomial F))
  :
    G
  :=
    blocks.mix (circuit.privates secret) masks

/-- Victor's share of the bundle: the wire blocks mixed with the public values. -/
def
  Blocks.opened
    (blocks  : Blocks G H wires)
    (circuit : Circuit F gates wires)
  :
    G
  :=
    ∑ index, circuit.publics index • blocks.wire index

/-- With the public values folded back in, Peggy's bundle mixes the whole secret. -/
theorem
  Blocks.bundle_add_opened
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (blocks   : Blocks G H wires)
    (matching : circuit.Matches secret)
    (masks    : Three (Polynomial F))
  :
    blocks.bundle circuit secret masks + blocks.opened circuit = blocks.mix secret masks
  :=
    by
    conv_rhs => rw [← matching.split]
    simp only [
      Blocks.bundle,
      Blocks.mix,
      Blocks.opened,
      Pi.add_apply,
      add_smul,
      Finset.sum_add_distrib
    ]
    abel
