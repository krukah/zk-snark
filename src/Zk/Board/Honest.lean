import Zk.Blocks.Trusted
import Zk.Board
import Zk.Setup.Trusted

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
      (board.setup.sealed 0) board.setup.paired trapdoor board.points circuit
    distinct  : Function.Injective board.points
    outside   : (vanishing board.points).eval trapdoor.hidden ≠ 0
