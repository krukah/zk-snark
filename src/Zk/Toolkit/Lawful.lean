import Zk.Defect
import Zk.Toolkit
import Zk.Verifier

variable
  {F        : Type}
  {Commit   : Type}
  {Reveal   : Type}
  {Bundle   : Type}
  {Random   : Type}
  {gates    : ℕ}
  {wires    : ℕ}
  [Field F]

/-- What Peggy's tools owe Victor's checks: whatever the randomness, a satisfying secret encodes with no defect, an
honest reveal of a true value passes, and so does an honest bundle. -/
structure
  Toolkit.Lawful
    (toolkit  : Toolkit F Commit Reveal Bundle Random gates wires)
    (verifier : Verifier F Commit Reveal Bundle gates wires)
  :
    Prop
  where
    encodes : ∀ circuit secret random, circuit.Satisfied secret →
      defect verifier.vanish (toolkit.encode circuit secret random) = 0
    reveals : ∀ point poly, verifier.verify point (toolkit.commit poly) (poly.eval point) (toolkit.reveal point poly)
    bundles : ∀ circuit secret random, circuit.Satisfied secret →
      verifier.tether circuit (fun label => toolkit.commit (toolkit.encode circuit secret random label))
        (toolkit.bundle circuit secret random)

/-- With lawful tools, an honest Peggy always convinces Victor. -/
theorem
  Toolkit.Lawful.complete
    {toolkit  : Toolkit F Commit Reveal Bundle Random gates wires}
    {verifier : Verifier F Commit Reveal Bundle gates wires}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (lawful   : toolkit.Lawful verifier)
    (correct  : circuit.Satisfied secret)
    (sample   : Circuit F gates wires → Four Commit → F)
    (random   : Random)
  :
    verifier.Accepts sample circuit (toolkit.prove sample circuit secret random)
  :=
    by
    have balance := fun point => congrArg (Polynomial.eval point) (lawful.encodes circuit secret random correct)
    simp only [
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_zero
    ] at balance
    exact ⟨sub_eq_zero.mp (balance _), fun _ => lawful.reveals _ _, lawful.bundles _ _ _ correct⟩
