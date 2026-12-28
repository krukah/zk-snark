import Zk.Board
import Zk.Setup.Capped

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
  {board  : Board F G H Target gates wires}

/-- With linear masks, an honest Peggy's commits and reveals read only the first `gates + 3` sealed powers. -/
theorem
  Board.capped
    {masks    : Three (Polynomial F)}
    (distinct : Function.Injective board.points)
    (short    : ∀ port, (masks port).natDegree ≤ 1)
    (sample   : Circuit F gates wires → Four G → F)
    (circuit  : Circuit F gates wires)
    (secret   : Fin wires → F)
    (label    : Label)
  :
    let proof := board.toolkit.prove sample circuit secret masks
    let poly := encode board.points circuit secret masks label
    let point := sample circuit proof.commits
    proof.commits label = board.setup.commitUpTo (gates + 2) poly ∧
      proof.reveals label = board.setup.commitUpTo (gates + 2) (poly /ₘ (Polynomial.X - Polynomial.C point))
  :=
    have bounded := encode_degree distinct short label
    ⟨board.setup.commit_capped bounded, board.setup.reveal_capped bounded _⟩
