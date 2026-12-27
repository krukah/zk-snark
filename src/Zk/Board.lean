import Zk.Simulate.Hidden

/-- The toxic waste: the hidden point and the three weights. -/
structure
  Trapdoor
    (F : Type)
  where
    hidden : F
    weight : Four F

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

/-- The ceremony was honest: everything published hides the one trapdoor, and the gate points are apart. -/
structure
  Board.Honest
    (board    : Board F G H Target gates wires)
    (trapdoor : Trapdoor F)
  :
    Prop
  where
    trusted   : board.setup.Trusted trapdoor.hidden
    published : ∀ circuit, (board.blocks circuit).Trusted
      (board.setup.sealed 0) board.setup.paired trapdoor.hidden trapdoor.weight board.points circuit
    distinct  : Function.Injective board.points
    outside   : (vanishing board.points).eval trapdoor.hidden ≠ 0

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

/-- Peggy's proof when the hash is a random table and the masks are linear. -/
noncomputable def
  Board.drawn
    (board   : Board F G H Target gates wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (draw    : (Four G → F) × Four (F × F))
  :
    Proof F G G G
  :=
    realProof board.setup board.points board.blocks circuit secret draw.1 draw.2
