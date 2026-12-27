import Zk.Board
import Zk.Simulate.Match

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
  {board    : Board F G H Target gates wires}
  {trapdoor : Trapdoor F}
  {sample   : Circuit F gates wires → Four G → F}
  {circuit  : Circuit F gates wires}
  {secret   : Fin wires → F}

/-- Where the sampled point is clear, the real proof is the simulator's output on the view of the masks. -/
theorem
  Board.simulated
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (masks   : Four (F × F))
    (clear   : Clear trapdoor.hidden board.points
      (sample circuit ((encode board.points circuit secret fun label => linear (masks label)).map board.setup.commit)))
  :
    board.prove sample circuit secret (fun label => linear (masks label)) =
      simulate (board.setup.sealed 0) trapdoor.hidden trapdoor.weight board.points sample circuit
        ((board.blocks circuit).opened circuit)
        (view (base := board.setup.sealed 0) sample circuit secret honest.outside masks)
  :=
    by
    have moved := clear_view (outside := honest.outside) honest.trusted masks honest.distinct correct clear
    have atHidden := hidden_completed (base := board.setup.sealed 0) (sample := sample) (outside := honest.outside)
      masks honest.distinct correct
    have atPoint := sampled_completed (outside := honest.outside) masks honest.distinct correct moved
    simp only [Board.prove, _root_.prove, simulate, snark]
    rw [commits_completed (sample := sample) (outside := honest.outside) honest.trusted masks honest.distinct correct]
    congr 1
    · exact funext atPoint
    · exact funext fun label =>
        (reveal_value honest.trusted moved.1 _).trans (by rw [atHidden, atPoint])
    · rw [
        eq_sub_of_add_eq (bundle_opened correct.2 _),
        bundle_value (honest.published circuit),
        atHidden,
        atHidden,
        atHidden
      ]
      rfl
