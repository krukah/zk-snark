import Zk.Accepts
import Zk.Laws
import Zk.Prove

/-- An honest Peggy always convinces Victor. -/
theorem
  complete
    {F       : Type}
    {Commit  : Type}
    {Reveal  : Type}
    {Bundle  : Type}
    {Random  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    {toolkit : Toolkit F Commit Reveal Bundle Random gates wires}
    {verify  : F → Commit → F → Reveal → Prop}
    {tether  : Circuit F gates wires → Four Commit → Bundle → Prop}
    {vanish  : Polynomial F}
    {circuit : Circuit F gates wires}
    {secret  : Fin wires → F}
    {random  : Random}
    (encodes : Encodes toolkit.encode vanish)
    (reveals : Reveals toolkit.commit toolkit.reveal verify)
    (bundles : Bundles toolkit tether)
    (correct : circuit.Satisfied secret)
  :
    Accepts toolkit.sample verify tether vanish circuit (prove toolkit circuit secret random)
  :=
    by
    let sampled := (prove toolkit circuit secret random).commits |> toolkit.sample circuit
    have balance := congrArg (Polynomial.eval sampled) (encodes circuit secret random correct)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul] at balance
    exact ⟨balance, fun _ => reveals _ _, bundles _ _ _ correct⟩
