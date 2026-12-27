import Zk.Proof
import Zk.Toolkit

/-- Peggy's whole job: from the secret to the message. -/
noncomputable def
  prove
    {F       : Type}
    {Commit  : Type}
    {Reveal  : Type}
    {Bundle  : Type}
    {Random  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (toolkit : Toolkit F Commit Reveal Bundle Random gates wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (random  : Random)
  :
    Proof F Commit Reveal Bundle
  :=
    let encoded := toolkit.encode circuit secret random
    let commits := encoded.map toolkit.commit
    let sampled := toolkit.sample circuit commits
    let scalars := encoded.map (Polynomial.eval sampled)
    let reveals := encoded.map (toolkit.reveal sampled)
    let bundled := toolkit.bundle circuit secret random
    { commits, scalars, reveals, bundled }
