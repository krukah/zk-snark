import Mathlib.Algebra.Group.Pi.Basic
import Zk.Circuit

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- The publicly stated values, with zero on every private wire. -/
def
  Circuit.publics
    (circuit : Circuit F gates wires)
  :
    Fin wires → F
  :=
    fun index => (circuit.stated index).getD 0

/-- The secret on its private wires, with zero on every public wire. -/
def
  Circuit.privates
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Fin wires → F
  :=
    fun index => if (circuit.stated index).isSome then 0 else secret index

/-- A secret that agrees with the public values is its private part plus the public values. -/
theorem
  Circuit.Matches.split
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (matching : circuit.Matches secret)
  :
    circuit.privates secret + circuit.publics = secret
  :=
    by
    funext index
    simp only [Pi.add_apply, Circuit.privates, Circuit.publics]
    cases stated : circuit.stated index with
    | none => simp
    | some value => simp [matching index value stated]

/-- Zero on the public wires, plus the public values, agrees with the public values. -/
theorem
  Circuit.matches_publics
    {circuit : Circuit F gates wires}
    {wire    : Fin wires → F}
    (hidden  : ∀ index, (circuit.stated index).isSome → wire index = 0)
  :
    circuit.Matches (wire + circuit.publics)
  :=
    by
    intro index value stated
    simp [Circuit.publics, stated, hidden index (by simp [stated])]
