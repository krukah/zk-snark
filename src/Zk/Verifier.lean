import Mathlib.Algebra.Polynomial.Eval.Defs
import Zk.Circuit
import Zk.Proof

/-- The checks Victor runs, whatever is inside them. -/
structure
  Verifier
    (F      : Type)
    (Commit : Type)
    (Reveal : Type)
    (Bundle : Type)
    (gates  : ℕ)
    (wires  : ℕ)
    [Field F]
  where
    vanish : Polynomial F
    verify : F → Commit → F → Reveal → Prop
    tether : Circuit F gates wires → Four Commit → Bundle → Prop

/-- Victor's decision, from public data alone, with Fiat–Shamir given by `sample`. -/
def
  Verifier.Accepts
    {F        : Type}
    {Commit   : Type}
    {Reveal   : Type}
    {Bundle   : Type}
    {gates    : ℕ}
    {wires    : ℕ}
    [Field F]
    (verifier : Verifier F Commit Reveal Bundle gates wires)
    (sample   : Circuit F gates wires → Four Commit → F)
    (circuit  : Circuit F gates wires)
    (proof    : Proof F Commit Reveal Bundle)
  :
    Prop
  :=
    let sampled := sample circuit proof.commits
    let scalars := proof.scalars
    let balance := scalars (.of .a) * scalars (.of .b) - scalars (.of .c) = scalars .h * verifier.vanish.eval sampled
    let matched := ∀ label, verifier.verify sampled (proof.commits label) (scalars label) (proof.reveals label)
    balance ∧ matched ∧ verifier.tether circuit proof.commits proof.bundled
