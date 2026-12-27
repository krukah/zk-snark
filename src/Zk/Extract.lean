import Zk.Linking
import Zk.Sound

/-- With no defect, the one secret behind `a`, `b`, `c` passes each gate. -/
theorem
  correct_of_defect
    {F        : Type}
    {gates    : ℕ}
    {wires    : ℕ}
    [Field F]
    {points   : Fin gates → F}
    {circuit  : Circuit F gates wires}
    {vanish   : Polynomial F}
    {locked   : Four (Polynomial F)}
    {secret   : Fin wires → F}
    (vanishes : ∀ gate, vanish.eval (points gate) = 0)
    (carries  : Carries points circuit locked secret)
    (flawless : defect vanish locked = 0)
  :
    circuit.Correct secret
  :=
    by
    funext gate
    obtain ⟨left, right, output⟩ := carries gate
    have balance := congrArg (Polynomial.eval (points gate)) flawless
    simp only [
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_zero,
      vanishes,
      mul_zero,
      sub_zero,
      left,
      right,
      output
    ] at balance
    exact sub_eq_zero.mp balance

/-- If Victor accepts, a satisfying secret exists or the sampled point is a root of the defect. -/
theorem
  extract
    {F        : Type}
    {Commit   : Type}
    {Reveal   : Type}
    {Bundle   : Type}
    {gates    : ℕ}
    {wires    : ℕ}
    [Field F]
    {sample   : Circuit F gates wires → Four Commit → F}
    {verify   : F → Commit → F → Reveal → Prop}
    {tether   : Circuit F gates wires → Four Commit → Bundle → Prop}
    {vanish   : Polynomial F}
    {points   : Fin gates → F}
    {locked   : Commit → Polynomial F}
    {circuit  : Circuit F gates wires}
    {proof    : Proof F Commit Reveal Bundle}
    (vanishes : ∀ gate, vanish.eval (points gate) = 0)
    (binding  : Binding locked verify)
    (linking  : Linking points locked tether)
    (accepts  : Accepts sample verify tether vanish circuit proof)
  :
    (∃ secret, circuit.Satisfied secret) ∨
    sample circuit proof.commits ∈ (defect vanish (proof.commits.map locked)).roots
  :=
    by
    obtain ⟨secret, matching, carries⟩ := linking _ _ _ accepts.2.2
    exact (sound binding accepts).imp_left fun flawless =>
      ⟨secret, correct_of_defect vanishes carries flawless, matching⟩
