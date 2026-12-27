import Zk.Algebraic.Knowledge
import Zk.Circuit.Public

variable
  {F       : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  {built   : Algebraic F wires}
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}

/-- Peggy never sees the public wires' blocks, so her bundle puts nothing on them. -/
def
  Algebraic.Private
    (built   : Algebraic F wires)
    (circuit : Circuit F gates wires)
  :
    Prop
  :=
    ∀ index, (circuit.stated index).isSome → built.wire index = 0

/-- Peggy's bundle with Victor's public share folded in, as Victor's check sees it. -/
def
  Algebraic.folded
    (built   : Algebraic F wires)
    (circuit : Circuit F gates wires)
  :
    Algebraic F wires
  :=
    { built with wire := built.wire + circuit.publics }

/-- An accepted algebraic proof yields a whole satisfying secret, or the sampled point is a root of the defect. -/
theorem
  extract_satisfied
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
    (hidden   : built.Private circuit)
    (symbolic : (built.folded circuit).Symbolic points circuit (proof.commits.map commitOf))
  :
    circuit.Satisfied (built.wire + circuit.publics) ∨
    sample circuit proof.commits ∈ (defect (vanishing points) (proof.commits.map commitOf)).roots
  :=
    (extract_knowledge distinct binding accepts symbolic).imp_left fun correct =>
      ⟨correct, Circuit.matches_publics hidden⟩
