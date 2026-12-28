import Zk.Board
import Zk.Trapdoor

variable
  {F        : Type}
  {G        : Type}
  {H        : Type}
  {Target   : Type}
  {gates    : ℕ}
  {wires    : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- The simulator: from the trapdoor and random values for the ports at the hidden and the sampled point, a proof. It
never sees a secret. -/
noncomputable def
  Board.simulate
    (board    : Board F G H Target gates wires)
    (trapdoor : Trapdoor F)
    (sample   : Circuit F gates wires → Four G → F)
    (circuit  : Circuit F gates wires)
    (view     : Three F × Three F)
  :
    Proof F G G G
  :=
    let base := board.setup.sealed 0
    let vanish := fun point => (vanishing board.points).eval point
    let opened := completed (vanish trapdoor.hidden) view.1
    let commits := fun label => opened label • base
    let sampled := sample circuit commits
    let scalars := completed (vanish sampled) view.2
    let reveals := fun label => ((opened label - scalars label) / (trapdoor.hidden - sampled)) • base
    let bundled := (∑ port, trapdoor.weight port * view.1 port) • base - (board.blocks circuit).opened circuit
    { commits, scalars, reveals, bundled }
