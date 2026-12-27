import Zk.Accepts
import Zk.Defect
import Zk.Laws

/-- If Victor accepts, the identity holds or the sampled point is a root of the defect. -/
theorem
  sound
    {F       : Type}
    {Commit  : Type}
    {Reveal  : Type}
    {Bundle  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    {sample  : Circuit F gates wires → Four Commit → F}
    {verify  : F → Commit → F → Reveal → Prop}
    {tether  : Circuit F gates wires → Four Commit → Bundle → Prop}
    {vanish  : Polynomial F}
    {locked  : Commit → Polynomial F}
    {circuit : Circuit F gates wires}
    {proof   : Proof F Commit Reveal Bundle}
    (binding : Binding locked verify)
    (accepts : Accepts sample verify tether vanish circuit proof)
  :
    defect vanish (proof.commits.map locked) = 0 ∨
    sample circuit proof.commits ∈ (defect vanish (proof.commits.map locked)).roots
  :=
    by
    obtain ⟨balance, matched, _⟩ := accepts
    have genuine := fun label => binding _ _ _ _ (matched label)
    refine or_iff_not_imp_left.mpr fun nonzero => (Polynomial.mem_roots nonzero).mpr ?_
    simp only [genuine] at balance
    simp only [
      Polynomial.IsRoot,
      defect,
      Four.map,
      Polynomial.eval_sub,
      Polynomial.eval_mul
    ]
    exact sub_eq_zero.mpr balance
