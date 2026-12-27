import Zk.Simulate.View

variable
  {F     : Type}
  {gates : ℕ}
  [Field F]

/-- A point where the vanishing polynomial is zero is a gate's point. -/
theorem
  gate_of_vanishing
    {points : Fin gates → F}
    {point  : F}
    (zero   : (vanishing points).eval point = 0)
  :
    ∃ gate, points gate = point
  :=
    by
    rw [vanishing, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at zero
    obtain ⟨gate, _, root⟩ := zero
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at root
    exact ⟨gate, root.symm⟩

/-- The points a sample must miss: the hidden point and every gate's point. -/
noncomputable def
  blocked
    [DecidableEq F]
    (hidden : F)
    (points : Fin gates → F)
  :
    Finset F
  :=
    insert hidden (Finset.univ.image points)

omit [Field F] in
/-- At most one more blocked point than gates. -/
theorem
  blocked_card
    [DecidableEq F]
    (hidden : F)
    (points : Fin gates → F)
  :
    (blocked hidden points).card ≤ gates + 1
  :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_image_le).trans (by simp)) 1)

/-- A point that is not clear is blocked. -/
theorem
  blocked_of_unclear
    [DecidableEq F]
    {hidden  : F}
    {points  : Fin gates → F}
    {point   : F}
    (unclear : ¬ Clear hidden points point)
  :
    point ∈ blocked hidden points
  :=
    by
    by_cases same : point = hidden
    · exact Finset.mem_insert.mpr (Or.inl same)
    · have zero : (vanishing points).eval point = 0 := by_contra fun nonzero => unclear ⟨same, nonzero⟩
      obtain ⟨gate, landed⟩ := gate_of_vanishing zero
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨gate, Finset.mem_univ _, landed⟩)

omit [Field F] in
/-- Tables whose answer at one query lands in a set: that set's share of all tables. -/
theorem
  landing_card
    {Query  : Type}
    [Fintype Query]
    [DecidableEq Query]
    [Fintype F]
    [DecidableEq F]
    (query  : Query)
    (target : Finset F)
  :
    (Finset.univ.filter fun table : Query → F => table query ∈ target).card * Fintype.card F =
      target.card * Fintype.card (Query → F)
  :=
    by
    let split := Equiv.piSplitAt query fun _ => F
    have moved :
        (Finset.univ.filter fun table : Query → F => table query ∈ target).card
          = (target ×ˢ (Finset.univ : Finset ({other // other ≠ query} → F))).card :=
      Finset.card_equiv split fun table => by simp [split]
    rw [
      moved,
      Finset.card_product,
      Fintype.card_congr split,
      Fintype.card_prod,
      Finset.card_univ
    ]
    ring
