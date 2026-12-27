import Zk.Shear
import Zk.Simulate

variable
  {F     : Type}
  {G     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]
  [AddCommGroup G]
  [Module F G]

/-- Where Fiat–Shamir lands for the values the simulator opens at the hidden point. -/
noncomputable def
  pointOf
    (base    : G)
    (hidden  : F)
    (points  : Fin gates → F)
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (opened  : Four F)
  :
    F
  :=
    sample circuit fun label => completed ((vanishing points).eval hidden) opened label • base

/-- A sampled point is clear when it misses the hidden point and every gate. -/
def
  Clear
    (hidden : F)
    (points : Fin gates → F)
    (point  : F)
  :
    Prop
  :=
    point ≠ hidden ∧ (vanishing points).eval point ≠ 0

variable
  {base    : G}
  {hidden  : F}
  {points  : Fin gates → F}
  {sample  : Circuit F gates wires → Four G → F}
  {circuit : Circuit F gates wires}

open Classical in
/-- The second step's slope at a point: the real one when the point is clear, else one. -/
noncomputable def
  slopeAt
    (hidden : F)
    (points : Fin gates → F)
    (point  : F)
  :
    F
  :=
    if (point - hidden) * (vanishing points).eval point = 0 then 1 else (point - hidden) * (vanishing points).eval point

/-- The fallback keeps every slope nonzero. -/
theorem
  slopeAt_ne_zero
    (point : F)
  :
    slopeAt hidden points point ≠ 0
  :=
    by
    unfold slopeAt
    split_ifs with flat
    · exact one_ne_zero
    · exact flat

/-- At a clear point, the slope is the real one. -/
theorem
  Clear.slope
    {point : F}
    (clear : Clear hidden points point)
  :
    slopeAt hidden points point = (point - hidden) * (vanishing points).eval point
  :=
    by
    simp [slopeAt, sub_ne_zero.mpr clear.1, clear.2]

/-- Real masks to the simulator's random values: first the values at the hidden point, then at the sampled one. -/
noncomputable def
  view
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (outside : (vanishing points).eval hidden ≠ 0)
  :
    Four (F × F) ≃ Four F × Four F
  :=
    let opened := fun label => (columnOf points circuit secret label).eval hidden
    let first := fun label =>
      shear fun second : F =>
        affine ((vanishing points).eval hidden) (opened label + second * hidden * (vanishing points).eval hidden)
          outside
    let second := fun values : Four F => fun label : Label =>
      let point := pointOf base hidden points sample circuit values
      affine (slopeAt hidden points point)
        ((columnOf points circuit secret label).eval point +
          (values label - opened label) / (vanishing points).eval hidden * (vanishing points).eval point)
        (slopeAt_ne_zero point)
    ((Equiv.piCongrRight first).trans (Equiv.arrowProdEquivProdArrow _ _ _)).trans
      (Equiv.prodShear (Equiv.refl _) fun values => Equiv.piCongrRight (second values))

/-- The first half of the view, spelled out. -/
theorem
  view_fst
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (masks   : Four (F × F))
    (label   : Label)
  :
    (view (base := base) sample circuit secret outside masks).1 label =
      (columnOf points circuit secret label).eval hidden + (masks label).2 * hidden * (vanishing points).eval hidden +
        (vanishing points).eval hidden * (masks label).1
  :=
    rfl

/-- The second half of the view, spelled out. -/
theorem
  view_snd
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (masks   : Four (F × F))
    (label   : Label)
  :
    let values := (view (base := base) sample circuit secret outside masks).1
    let point := pointOf base hidden points sample circuit values
    (view (base := base) sample circuit secret outside masks).2 label =
      (columnOf points circuit secret label).eval point +
        (values label - (columnOf points circuit secret label).eval hidden) / (vanishing points).eval hidden *
          (vanishing points).eval point +
        slopeAt hidden points point * (masks label).2
  :=
    rfl
