import Zk.Simulate.Count
import Zk.Simulate.Zero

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

/-- Fiat–Shamir as a random oracle: the sampled point is one table's answer to the commits. -/
def
  oracle
    (table : Four G → F)
  :
    Circuit F gates wires → Four G → F
  :=
    fun _ commits => table commits

/-- One uniform draw: the hash table and Peggy's linear masks. -/
abbrev
  Draw
    (F : Type)
    (G : Type)
  :
    Type
  :=
    (Four G → F) × Four (F × F)

/-- Peggy's proof for one draw of a hash table and linear masks. -/
noncomputable def
  Board.drawn
    (board   : Board F G H Target gates wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (draw    : Draw F G)
  :
    Proof F G G G
  :=
    board.prove (oracle draw.1) circuit secret fun label => linear (draw.2 label)

open scoped Classical in
/-- For one table, real and simulated proofs differ only where the table hits a blocked point. -/
theorem
  Board.close
    [Fintype F]
    {secret  : Fin wires → F}
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (event   : Proof F G G G → Prop)
    (table   : Four G → F)
  :
    let commitsOf := fun masks : Four (F × F) =>
      (encode board.points circuit secret fun label => linear (masks label)).map board.setup.commit
    let fake := fun view => simulate (board.setup.sealed 0) trapdoor.hidden trapdoor.weight board.points
      (oracle table) circuit ((board.blocks circuit).opened circuit) view
    let real := (Finset.univ.filter fun masks => event (board.drawn circuit secret (table, masks))).card
    let seen := (Finset.univ.filter fun view => event (fake view)).card
    let bad := (Finset.univ.filter fun masks => ¬ Clear trapdoor.hidden board.points (table (commitsOf masks))).card
    real ≤ seen + bad ∧ seen ≤ real + bad
  :=
    shifted_card (view (base := board.setup.sealed 0) (oracle table) circuit secret honest.outside) _ _ _
      (fun masks clear => Board.simulated honest correct masks clear) event
