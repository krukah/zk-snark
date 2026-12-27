import Mathlib.Algebra.Polynomial.Eval.Defs
import Style
import Zk.Circuit
import Zk.Proof

/-- Victor's decision, from public data alone. -/
def
  Accepts
    {F       : Type}
    {Commit  : Type}
    {Reveal  : Type}
    {Bundle  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (sample  : Circuit F gates wires → Four Commit → F)
    (verify  : F → Commit → F → Reveal → Prop)
    (tether  : Circuit F gates wires → Four Commit → Bundle → Prop)
    (vanish  : Polynomial F)
    (circuit : Circuit F gates wires)
    (proof   : Proof F Commit Reveal Bundle)
  :
    Prop
  :=
    let sampled := sample circuit proof.commits
    let scalars := proof.scalars
    let balance := scalars .a * scalars .b - scalars .c = scalars .h * vanish.eval sampled
    let matched := proof.commits.map (verify sampled) |>.apply scalars |>.apply proof.reveals
    balance ∧ matched.All ∧ tether circuit proof.commits proof.bundled
