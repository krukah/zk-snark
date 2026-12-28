import Zk.Generic.Accepted

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}
  {proof   : Generic F wires}
  {point   : F}

/-- Knowledge soundness: an accepted algebraic proof yields a satisfying witness, or the point is a root of its flaw. -/
theorem
  Generic.sound
    (distinct : Function.Injective points)
    (wide     : ∃ scale : F, scale ≠ 0 ∧ scale ≠ 1)
    (hidden   : proof.bundled.Private circuit)
    (accepted : proof.Accepted points circuit point)
  :
    circuit.Satisfied (proof.witness circuit) ∨ point ∈ (proof.flaw points).roots
  :=
    by
    obtain ⟨_, nonzero, nonunit⟩ := wide
    by_cases flawless : proof.flaw points = 0
    · have carries := accepted.carries distinct nonzero nonunit
      have vanishes := fun gate => Lagrange.eval_nodal_at_node (v := points) (Finset.mem_univ gate)
      exact Or.inl ⟨carries.correct vanishes flawless, Circuit.matches_publics hidden⟩
    · exact Or.inr ((Polynomial.mem_roots flawless).mpr accepted.root)
