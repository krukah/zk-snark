import Zk.Board.Honest
import Zk.Setup.Reveal
import Zk.Simulate
import Zk.Simulate.View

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
  {circuit  : Circuit F gates wires}
  {secret   : Fin wires → F}

/-- The commits an honest Peggy makes with linear masks. -/
noncomputable def
  Board.commits
    (board   : Board F G H Target gates wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Three (F × F))
  :
    Four G
  :=
    fun label => board.setup.commit (encode board.points circuit secret (fun port => linear (masks port)) label)

/-- What an honest Peggy's masks open for this secret: the ports' values at the hidden point, then at the one sampled
from the commits those values make. -/
noncomputable def
  Board.Honest.view
    (honest  : board.Honest trapdoor)
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Three (F × F) ≃ Three F × Three F
  :=
    let vanish := (vanishing board.points).eval trapdoor.hidden
    _root_.view (circuit.loads secret)
      (fun opened => sample circuit fun label => completed vanish opened label • board.setup.sealed 0) honest.outside

/-- The first half of the view is the honest polynomials' values at the hidden point. -/
private theorem
  Board.Honest.view_fst
    (honest : board.Honest trapdoor)
    (sample : Circuit F gates wires → Four G → F)
    (masks  : Three (F × F))
  :
    (honest.view sample circuit secret masks).1 = fun port =>
      (encode board.points circuit secret (fun port => linear (masks port)) (.of port)).eval trapdoor.hidden
  :=
    funext (view_hidden _ _ honest.outside masks)

/-- Honest commits seal the first half of the view, completed. -/
private theorem
  Board.Honest.commits_eq
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (sample  : Circuit F gates wires → Four G → F)
    (masks   : Three (F × F))
  :
    board.commits circuit secret masks = fun label =>
      completed ((vanishing board.points).eval trapdoor.hidden) (honest.view sample circuit secret masks).1 label •
        board.setup.sealed 0
  :=
    by
    funext label
    rw [
      Board.commits,
      honest.trusted.commit_eq,
      honest.view_fst,
      ← encode_completed honest.distinct correct.1 honest.outside
    ]

/-- Where the sampled point is clear, the real proof is the simulator's output on the view of the masks. -/
theorem
  Board.Honest.simulated
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (sample  : Circuit F gates wires → Four G → F)
    (masks   : Three (F × F))
    (clear   : Clear trapdoor.hidden board.points (sample circuit (board.commits circuit secret masks)))
  :
    board.toolkit.prove sample circuit secret (fun port => linear (masks port)) =
      board.simulate trapdoor sample circuit (honest.view sample circuit secret masks)
  :=
    by
    have commits := honest.commits_eq correct sample masks
    have second :
        (honest.view sample circuit secret masks).2
          = fun port =>
          (encode board.points circuit secret (fun port => linear (masks port)) (.of port)).eval
            (sample circuit (board.commits circuit secret masks)) :=
      by
      rw [commits] at clear ⊢
      exact funext (view_sampled clear)
    simp only [Board.simulate, ← commits]
    rw [
      second,
      honest.view_fst,
      ← encode_completed honest.distinct correct.1 honest.outside,
      ← encode_completed honest.distinct correct.1 clear.away,
      ← (honest.published circuit).mix_eq,
      ← Blocks.bundle_add_opened _ correct.2,
      add_sub_cancel_right
    ]
    simp only [← honest.trusted.reveal_eq clear.apart]
    rfl
