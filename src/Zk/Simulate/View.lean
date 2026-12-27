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

/-- What the sampled point must avoid: the hidden point and every gate. -/
def
  Avoids
    (hidden  : F)
    (points  : Fin gates → F)
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
  :
    Prop
  :=
    ∀ commits, sample circuit commits ≠ hidden ∧ (vanishing points).eval (sample circuit commits) ≠ 0

variable
  {base    : G}
  {hidden  : F}
  {points  : Fin gates → F}
  {sample  : Circuit F gates wires → Four G → F}
  {circuit : Circuit F gates wires}

/-- The slope of the second step is never zero. -/
theorem
  Avoids.slope
    (avoids : Avoids hidden points sample circuit)
    (opened : Four F)
  :
    let point := pointOf base hidden points sample circuit opened
    (point - hidden) * (vanishing points).eval point ≠ 0
  :=
    mul_ne_zero (sub_ne_zero.mpr (avoids _).1) (avoids _).2

/-- Real masks to the simulator's random values: first the values at the hidden point, then at the sampled one. -/
noncomputable def
  view
    (secret  : Fin wires → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (avoids  : Avoids hidden points sample circuit)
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
      affine ((point - hidden) * (vanishing points).eval point)
        ((columnOf points circuit secret label).eval point +
          (values label - opened label) / (vanishing points).eval hidden * (vanishing points).eval point)
        (avoids.slope values)
    ((Equiv.piCongrRight first).trans (Equiv.arrowProdEquivProdArrow _ _ _)).trans
      (Equiv.prodShear (Equiv.refl _) fun values => Equiv.piCongrRight (second values))

/-- The first half of the view, spelled out. -/
theorem
  view_fst
    (secret  : Fin wires → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (avoids  : Avoids hidden points sample circuit)
    (masks   : Four (F × F))
    (label   : Label)
  :
    (view (base := base) secret outside avoids masks).1 label =
      (columnOf points circuit secret label).eval hidden + (masks label).2 * hidden * (vanishing points).eval hidden +
        (vanishing points).eval hidden * (masks label).1
  :=
    rfl

/-- The second half of the view, spelled out. -/
theorem
  view_snd
    (secret  : Fin wires → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (avoids  : Avoids hidden points sample circuit)
    (masks   : Four (F × F))
    (label   : Label)
  :
    let values := (view (base := base) secret outside avoids masks).1
    let point := pointOf base hidden points sample circuit values
    (view (base := base) secret outside avoids masks).2 label =
      (columnOf points circuit secret label).eval point +
        (values label - (columnOf points circuit secret label).eval hidden) / (vanishing points).eval hidden *
          (vanishing points).eval point +
        (point - hidden) * (vanishing points).eval point * (masks label).2
  :=
    rfl
