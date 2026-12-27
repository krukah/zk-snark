import Zk.Algebraic
import Zk.Extract

variable
  {F       : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  {built   : Algebraic F wires}
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}
  {locked  : Four (Polynomial F)}

/-- With every weight zero, nothing is left over: the bundle used no free sealed powers. -/
theorem
  Algebraic.Symbolic.free
    (symbolic : built.Symbolic points circuit locked)
  :
    built.free = 0
  :=
    by
    simpa using symbolic 0

/-- One weight at a time: each committed polynomial is its part of the bundle. -/
theorem
  Algebraic.Symbolic.part
    (symbolic : built.Symbolic points circuit locked)
    (label    : Label)
    (plain    : label ≠ .h)
  :
    built.part points circuit label = locked label
  :=
    by
    have single := symbolic fun other => if other = label then 1 else 0
    simp only [symbolic.free, add_zero] at single
    cases label <;> simp_all

/-- Knowledge: the extractor reads the secret off the bundle's wire coefficients. -/
theorem
  knowledge
    (distinct : Function.Injective points)
    (symbolic : built.Symbolic points circuit locked)
  :
    Carries points circuit locked built.wire
  :=
    by
    intro gate
    simp only [
      ← symbolic.part .a nofun,
      ← symbolic.part .b nofun,
      ← symbolic.part .c nofun,
      part_masked
    ]
    exact ⟨masked_eval distinct _ _ gate, masked_eval distinct _ _ gate, masked_eval distinct _ _ gate⟩

/-- An accepted algebraic proof yields its own secret: correct, or the sampled point is a root of the defect. -/
theorem
  extract_knowledge
    {Commit   : Type}
    {Reveal   : Type}
    {Bundle   : Type}
    {sample   : Circuit F gates wires → Four Commit → F}
    {verify   : F → Commit → F → Reveal → Prop}
    {tether   : Circuit F gates wires → Four Commit → Bundle → Prop}
    {commitOf : Commit → Polynomial F}
    {proof    : Proof F Commit Reveal Bundle}
    (distinct : Function.Injective points)
    (binding  : Binding commitOf verify)
    (accepts  : Accepts sample verify tether (vanishing points) circuit proof)
    (symbolic : built.Symbolic points circuit (proof.commits.map commitOf))
  :
    circuit.Correct built.wire ∨
    sample circuit proof.commits ∈ (defect (vanishing points) (proof.commits.map commitOf)).roots
  :=
    (sound binding accepts).imp_left
      (correct_of_defect (vanishing_eval points) (knowledge distinct symbolic))
