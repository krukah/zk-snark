import Zk.Odds
import Zk.Simulate.Hidden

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
  {first    : Fin wires → F}
  {second   : Fin wires → F}

open scoped Classical in
/-- Summed over every table, the two secrets' counts differ by at most the blocked draws of each. -/
theorem
  Board.hiding_count
    [Fintype F]
    [Fintype G]
    [DecidableEq G]
    (honest    : board.Honest trapdoor)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    let count := fun secret => (Finset.univ.filter fun draw => event (board.drawn circuit secret draw)).card
    count first * Fintype.card F ≤
      count second * Fintype.card F + 2 * (gates + 1) * Fintype.card (Draw F G)
  :=
    by
    intro count
    have bounded := fun secret => unclear_card trapdoor.hidden board.points fun masks : Four (F × F) =>
      (encode board.points circuit secret fun label => linear (masks label)).map board.setup.commit
    have summed := Finset.sum_le_sum fun table (_ : table ∈ Finset.univ) =>
      (Board.close honest satisfies event table).1.trans
        (Nat.add_le_add_right (Board.close honest satisfied event table).2 _)
    simp only [Finset.sum_add_distrib] at summed
    have scaled := Nat.mul_le_mul_right (Fintype.card F) summed
    simp only [add_mul] at scaled
    simp only [count, Fintype.card_prod, pairs_card]
    linarith [bounded first, bounded second]

/-- One secret's chance of an event exceeds the other's by at most `2 (gates + 1) / |F|`. -/
theorem
  Board.shifts
    [Fintype F]
    [Fintype G]
    [DecidableEq G]
    (honest    : board.Honest trapdoor)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    chance (fun draw => event (board.drawn circuit first draw)) ≤
      chance (fun draw => event (board.drawn circuit second draw)) + (2 * (gates + 1) : ℕ) / Fintype.card F
  :=
    by
    classical
    exact chance_le_add Fintype.card_pos (Board.hiding_count honest satisfies satisfied event)

/-- Zero-knowledge: between any two satisfying secrets, any event's chance moves by at most `2 (gates + 1) / |F|`. -/
theorem
  Board.hiding
    [Fintype F]
    [Fintype G]
    [DecidableEq G]
    (honest    : board.Honest trapdoor)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    |chance (fun draw => event (board.drawn circuit first draw)) -
      chance (fun draw => event (board.drawn circuit second draw))| ≤ (2 * (gates + 1) : ℕ) / Fintype.card F
  :=
    abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr (Board.shifts honest satisfies satisfied event),
        sub_le_iff_le_add'.mpr (Board.shifts honest satisfied satisfies event)⟩
