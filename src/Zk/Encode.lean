import Mathlib.LinearAlgebra.Lagrange
import Zk.Laws
import Zk.Carries

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- The polynomial through each gate's value, at that gate's point. -/
noncomputable def
  column
    (points : Fin gates → F)
    (values : Fin gates → F)
  :
    Polynomial F
  :=
    Lagrange.interpolate Finset.univ points values

/-- Zero at every gate's point, and nowhere else. -/
noncomputable def
  vanishing
    (points : Fin gates → F)
  :
    Polynomial F
  :=
    ∏ gate, (Polynomial.X - Polynomial.C (points gate))

/-- A column, plus a random multiple of the vanishing polynomial. -/
noncomputable def
  masked
    (points : Fin gates → F)
    (values : Fin gates → F)
    (mask   : Polynomial F)
  :
    Polynomial F
  :=
    column points values + mask * vanishing points

/-- Interpolate the three columns with masks, then divide out the vanishing polynomial. -/
noncomputable def
  encode
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Four (Polynomial F))
  :
    Four (Polynomial F)
  :=
    let left   := masked points (circuit.left.mulVec secret) (masks .a)
    let right  := masked points (circuit.right.mulVec secret) (masks .b)
    let output := masked points (circuit.output.mulVec secret) (masks .c)
    let excess := left * right - output
    fun
      | .a => left
      | .b => right
      | .c => output
      | .h => excess /ₘ vanishing points

/-- The vanishing polynomial is zero at each gate's point. -/
theorem
  vanishing_eval
    (points : Fin gates → F)
    (gate   : Fin gates)
  :
    (vanishing points).eval (points gate) = 0
  :=
    by
    rw [vanishing, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ gate) (by simp)

/-- A mask never changes the value at a gate's point. -/
theorem
  masked_eval
    {points   : Fin gates → F}
    (distinct : Function.Injective points)
    (values   : Fin gates → F)
    (mask     : Polynomial F)
    (gate     : Fin gates)
  :
    (masked points values mask).eval (points gate) = values gate
  :=
    by
    rw [
      masked,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      vanishing_eval,
      mul_zero,
      add_zero,
      column,
      Lagrange.eval_interpolate_at_node _ distinct.injOn (Finset.mem_univ gate)
    ]

/-- The honest encoding carries the secret, whatever the masks. -/
theorem
  encode_carries
    {points   : Fin gates → F}
    (distinct : Function.Injective points)
    (circuit  : Circuit F gates wires)
    (secret   : Fin wires → F)
    (masks    : Four (Polynomial F))
  :
    Carries points circuit (encode points circuit secret masks) secret
  :=
    fun gate =>
      ⟨masked_eval distinct _ _ gate, masked_eval distinct _ _ gate, masked_eval distinct _ _ gate⟩
