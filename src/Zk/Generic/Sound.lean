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
  {scale    : F}

/-- The committed polynomials carry the bundle's wire coefficients, with the public values folded in. -/
theorem
  Generic.Accepted.carries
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

/-- Knowledge soundness for algebraic Peggy: the extractor's secret satisfies the circuit, or she hit a root. -/
theorem
  generic_sound
    (distinct : Function.Injective points)
    (accepted : proof.Accepted points circuit point)
    (nonzero  : scale ≠ 0)
    (nonunit  : scale ≠ 1)
    (hidden   : proof.bundled.Private circuit)
  :
    circuit.Satisfied (proof.bundled.wire + circuit.publics) ∨
    point ∈ (defect (vanishing points) proof.locked).roots
  :=
    by
    by_cases flawless : defect (vanishing points) proof.locked = 0
    · left
      have carries := accepted.carries distinct nonzero nonunit
      exact ⟨correct_of_defect (vanishing_eval points) carries flawless, Circuit.matches_publics hidden⟩
    · exact Or.inr ((Polynomial.mem_roots flawless).mpr accepted.root)
