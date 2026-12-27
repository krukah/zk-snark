import Mathlib.Tactic.FieldSimp
import Zk.Simulate.View

variable
  {F       : Type}
  {G       : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  [AddCommGroup G]
  [Module F G]
  {base    : G}
  {hidden  : F}
  {points  : Fin gates → F}
  {sample  : Circuit F gates wires → Four G → F}
  {circuit : Circuit F gates wires}
  {secret  : Fin wires → F}

/-- A linearly masked column, evaluated. -/
theorem
  masked_linear
    (values : Fin gates → F)
    (mask   : F × F)
    (point  : F)
  :
    (masked points values (linear mask)).eval point =
      (column points values).eval point + (mask.1 + mask.2 * point) * (vanishing points).eval point
  :=
    by
    simp [masked, linear]

/-- Each of `a`, `b`, `c` is its column with its own linear mask. -/
theorem
  encode_label
    (masks : Four (F × F))
    (label : Label)
    (plain : label ≠ .h)
  :
    encode points circuit secret (fun label => linear (masks label)) label =
      masked points ((circuit.feeds label).mulVec secret) (linear (masks label))
  :=
    by
    cases label <;> first | rfl | exact absurd rfl plain

/-- The first half of the view is the masked values at the hidden point. -/
theorem
  view_hidden
    {outside : (vanishing points).eval hidden ≠ 0}
    (masks   : Four (F × F))
    (label   : Label)
    (plain   : label ≠ .h)
  :
    (view (base := base) sample circuit secret outside masks).1 label =
      (encode points circuit secret (fun label => linear (masks label)) label).eval hidden
  :=
    by
    rw [
      encode_label masks label plain,
      masked_linear,
      view_fst,
      columnOf
    ]
    ring

/-- The second half of the view is the masked values at the sampled point. -/
theorem
  view_sampled
    {outside : (vanishing points).eval hidden ≠ 0}
    (masks   : Four (F × F))
    (label   : Label)
    (plain   : label ≠ .h)
    (clear   : Clear hidden points
      (pointOf base hidden points sample circuit (view (base := base) sample circuit secret outside masks).1))
  :
    let opened := (view (base := base) sample circuit secret outside masks).1
    (view (base := base) sample circuit secret outside masks).2 label =
      (encode points circuit secret (fun label => linear (masks label)) label).eval
        (pointOf base hidden points sample circuit opened)
  :=
    by
    intro opened
    rw [
      encode_label masks label plain,
      masked_linear,
      view_snd,
      clear.slope,
      view_fst,
      columnOf
    ]
    field_simp
    ring
