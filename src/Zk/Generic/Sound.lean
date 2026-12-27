import Zk.Generic.Extract

variable
  {F        : Type}
  {gates    : ℕ}
  {wires    : ℕ}
  [Field F]
  {points   : Fin gates → F}
  {circuit  : Circuit F gates wires}
  {proof    : Generic F wires}
  {point    : F}

/-- The committed polynomials carry the bundle's wire coefficients, with the public values folded in. -/
theorem
  Generic.Accepted.carries
    {scale    : F}
    (distinct : Function.Injective points)
    (accepted : proof.Accepted points circuit point)
    (nonzero  : scale ≠ 0)
    (nonunit  : scale ≠ 1)
  :
    Carries points circuit proof.locked (proof.bundled.wire + circuit.publics)
  :=
    by
    intro gate
    simp only [
      ← accepted.part nonzero nonunit .a nofun,
      ← accepted.part nonzero nonunit .b nofun,
      ← accepted.part nonzero nonunit .c nofun,
      part_masked
    ]
    exact ⟨masked_eval distinct _ _ gate, masked_eval distinct _ _ gate, masked_eval distinct _ _ gate⟩

/-- The secret the extractor reads off an algebraic proof: the bundle's wire coefficients, plus the public values. -/
def
  Generic.witness
    (proof   : Generic F wires)
    (circuit : Circuit F gates wires)
  :
    Fin wires → F
  :=
    proof.bundled.wire + circuit.publics

/-- Knowledge soundness: an accepted algebraic proof yields a satisfying secret, or the sampled point was a root. -/
theorem
  Generic.sound
    (distinct : Function.Injective points)
    (wide     : ∃ scale : F, scale ≠ 0 ∧ scale ≠ 1)
    (hidden   : proof.bundled.Private circuit)
    (accepted : proof.Accepted points circuit point)
  :
    circuit.Satisfied (proof.witness circuit) ∨ point ∈ (defect (vanishing points) proof.locked).roots
  :=
    by
    obtain ⟨_, nonzero, nonunit⟩ := wide
    by_cases flawless : defect (vanishing points) proof.locked = 0
    · have carries := accepted.carries distinct nonzero nonunit
      exact Or.inl ⟨correct_of_defect (vanishing_eval points) carries flawless, Circuit.matches_publics hidden⟩
    · exact Or.inr ((Polynomial.mem_roots flawless).mpr accepted.root)
