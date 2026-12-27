import Zk.Board
import Zk.Board.Honest
import Zk.Bundle.Complete
import Zk.Trapdoor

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

/-- Honest bundles pass Victor's check. -/
theorem
  Board.bundles
    {board    : Board F G H Target gates wires}
    {trapdoor : Trapdoor F}
    {sample   : Circuit F gates wires → Four G → F}
    (honest   : board.Honest trapdoor)
  :
    Bundles (snark board.setup board.points sample (bundleFrom board.blocks)) (Tethered board.setup board.blocks)
  :=
    by
    intro circuit secret masks satisfied
    simp only [
      Tethered,
      bundle_opened satisfied.2,
      snark,
      Four.map,
      commit_eq honest.trusted,
      bundle_value (honest.published circuit),
      (honest.published circuit).weighted,
      map_smul,
      LinearMap.smul_apply,
      smul_smul
    ]
    module

/-- Completeness: an honest Peggy always convinces Victor. -/
theorem
  Board.complete
    {board    : Board F G H Target gates wires}
    {trapdoor : Trapdoor F}
    {sample   : Circuit F gates wires → Four G → F}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (honest   : board.Honest trapdoor)
    (correct  : circuit.Satisfied secret)
    (masks    : Four (Polynomial F))
  :
    board.Accepts sample circuit (board.prove sample circuit secret masks)
  :=
    snark_complete honest.trusted honest.distinct (Board.bundles honest) correct
