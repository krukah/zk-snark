import Zk.Simulate.Hidden

variable
  {F       : Type}
  {G       : Type}
  {H       : Type}
  {Target  : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]
  {setup   : Setup F G H Target}
  {hidden  : F}
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}
  {blocks  : Circuit F gates wires → Blocks G H wires}
  {weight  : Four F}

open scoped Classical in
/-- Zero-knowledge over a random oracle: for uniform tables and masks, two secrets' proofs differ by at most
`2 (gates + 1) / |F|` in the chance of any event. -/
theorem
  zero_knowledge
    [Fintype F]
    [Fintype G]
    [DecidableEq G]
    {first     : Fin wires → F}
    {second    : Fin wires → F}
    (outside   : (vanishing points).eval hidden ≠ 0)
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
    (distinct  : Function.Injective points)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    let real := fun secret => (Finset.univ.filter fun pair : (Four G → F) × Four (F × F) =>
      event (realProof setup points blocks circuit secret pair.1 pair.2)).card
    real first * Fintype.card F ≤
      real second * Fintype.card F + 2 * (gates + 1) * Fintype.card ((Four G → F) × Four (F × F))
  :=
    by
    intro real
    have bounded := fun secret => unclear_card hidden points fun masks : Four (F × F) =>
      (encode points circuit secret fun label => linear (masks label)).map setup.commit
    have summed := Finset.sum_le_sum fun table (_ : table ∈ Finset.univ) =>
      (table_close (weight := weight) outside trusted published distinct satisfies event table).1.trans
        (Nat.add_le_add_right (table_close outside trusted published distinct satisfied event table).2 _)
    simp only [Finset.sum_add_distrib] at summed
    have scaled := Nat.mul_le_mul_right (Fintype.card F) summed
    simp only [add_mul] at scaled
    simp only [real, Fintype.card_prod]
    rw [
      pairs_card fun table masks => event (realProof setup points blocks circuit first table masks),
      pairs_card fun table masks => event (realProof setup points blocks circuit second table masks)
    ]
    linarith [bounded first, bounded second]
