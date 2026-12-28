import Zk.Board.Honest
import Zk.Setup.Reveal
import Zk.Toolkit.Lawful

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
  {board    : Board F G H Target gates wires}
  {trapdoor : Trapdoor F}

/-- Honest bundles pass Victor's check. -/
private theorem
  Board.Honest.bundles
    {circuit : Circuit F gates wires}
    {secret  : Fin wires → F}
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (masks   : Three (Polynomial F))
  :
    board.verifier.tether circuit (fun label => board.setup.commit (encode board.points circuit secret masks label))
      ((board.blocks circuit).bundle circuit secret masks)
  :=
    by
    simp only [
      Board.verifier,
      Blocks.bundle_add_opened _ correct.2,
      (honest.published circuit).mix_eq,
      (honest.published circuit).weighted,
      honest.trusted.commit_eq,
      map_smul,
      LinearMap.smul_apply,
      smul_smul,
      ← Finset.sum_smul,
      mul_comm
    ]

/-- After an honest ceremony, Peggy's concrete tools pass Victor's concrete checks. -/
private theorem
  Board.Honest.lawful
    (honest : board.Honest trapdoor)
  :
    board.toolkit.Lawful board.verifier
  where
    encodes := fun _ _ _ correct => encode_flawless honest.distinct correct.1
    reveals := honest.trusted.reveals
    bundles := fun _ _ masks correct => honest.bundles correct masks

/-- Completeness: an honest Peggy always convinces Victor. -/
theorem
  Board.complete
    {circuit : Circuit F gates wires}
    {secret  : Fin wires → F}
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (sample  : Circuit F gates wires → Four G → F)
    (masks   : Three (Polynomial F))
  :
    board.verifier.Accepts sample circuit (board.toolkit.prove sample circuit secret masks)
  :=
    honest.lawful.complete correct sample masks
