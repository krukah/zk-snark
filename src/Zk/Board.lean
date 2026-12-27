import Zk.Accepts
import Zk.Bundle
import Zk.Prove
import Zk.Snark

/-- Everything published before any proof: the setup, the circuit's blocks, and the gate points. -/
structure
  Board
    (F      : Type)
    (G      : Type)
    (H      : Type)
    (Target : Type)
    (gates  : ℕ)
    (wires  : ℕ)
    [Field F]
    [AddCommGroup G]
    [AddCommGroup H]
    [AddCommGroup Target]
    [Module F G]
    [Module F H]
    [Module F Target]
  where
    setup  : Setup F G H Target
    blocks : Circuit F gates wires → Blocks G H wires
    points : Fin gates → F

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- Peggy's proof, with Fiat–Shamir given by `sample`. -/
noncomputable def
  Board.prove
    (board   : Board F G H Target gates wires)
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Four (Polynomial F))
  :
    Proof F G G G
  :=
    _root_.prove (snark board.setup board.points sample (bundleFrom board.blocks)) circuit secret masks

/-- Victor's decision. -/
def
  Board.Accepts
    (board   : Board F G H Target gates wires)
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (proof   : Proof F G G G)
  :
    Prop
  :=
    _root_.Accepts sample board.setup.Verify (Tethered board.setup board.blocks) (vanishing board.points) circuit proof
