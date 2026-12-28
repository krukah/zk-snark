import Mathlib.Algebra.Polynomial.Eval.Defs
import Zk.Circuit
import Zk.Proof

/-- The tools Peggy uses, whatever is inside them. -/
structure
  Toolkit
    (F      : Type)
    (Commit : Type)
    (Reveal : Type)
    (Bundle : Type)
    (Random : Type)
    (gates  : ℕ)
    (wires  : ℕ)
    [Field F]
  where
    encode : Circuit F gates wires → (Fin wires → F) → Random → Four (Polynomial F)
    commit : Polynomial F → Commit
    reveal : F → Polynomial F → Reveal
    bundle : Circuit F gates wires → (Fin wires → F) → Random → Bundle

/-- Peggy's whole job, from the secret to the message, with Fiat–Shamir given by `sample`. -/
def
  Toolkit.prove
    {F       : Type}
    {Commit  : Type}
    {Reveal  : Type}
    {Bundle  : Type}
    {Random  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (toolkit : Toolkit F Commit Reveal Bundle Random gates wires)
    (sample  : Circuit F gates wires → Four Commit → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (random  : Random)
  :
    Proof F Commit Reveal Bundle
  :=
    let encoded := toolkit.encode circuit secret random
    let commits := fun label => toolkit.commit (encoded label)
    let sampled := sample circuit commits
    let scalars := fun label => (encoded label).eval sampled
    let reveals := fun label => toolkit.reveal sampled (encoded label)
    let bundled := toolkit.bundle circuit secret random
    { commits, scalars, reveals, bundled }
