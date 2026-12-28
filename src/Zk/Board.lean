import Zk.Blocks
import Zk.Encode
import Zk.Setup
import Zk.Toolkit
import Zk.Verifier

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

/-- Peggy's concrete tools: Lagrange encoding with masks, KZG commits and reveals, and the blocks' bundle. -/
noncomputable def
  Board.toolkit
    (board : Board F G H Target gates wires)
  :
    Toolkit F G G G (Three (Polynomial F)) gates wires
  where
    encode := encode board.points
    commit := board.setup.commit
    reveal := board.setup.reveal
    bundle := fun circuit => (board.blocks circuit).bundle circuit

/-- Victor's concrete checks. The tether: the bundle, with the public values folded in, matches the ports' commits
under the sealed weights. -/
noncomputable def
  Board.verifier
    (board : Board F G H Target gates wires)
  :
    Verifier F G G G gates wires
  where
    vanish := vanishing board.points
    verify := board.setup.Verify
    tether := fun circuit commits bundled =>
      board.setup.pairing (bundled + (board.blocks circuit).opened circuit) board.setup.paired =
        ∑ port, board.setup.pairing (commits (.of port)) ((board.blocks circuit).weighted port)
