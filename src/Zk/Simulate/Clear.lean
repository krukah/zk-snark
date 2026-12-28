import Zk.Masked
import Zk.Oracle

variable
  {F      : Type}
  {gates  : ℕ}
  [Field F]
  {hidden : F}
  {points : Fin gates → F}

/-- Zero exactly where a sampled point must not land: on the hidden point or on a gate's. -/
noncomputable def
  pitfalls
    (hidden : F)
    (points : Fin gates → F)
  :
    Polynomial F
  :=
    (Polynomial.X - Polynomial.C hidden) * vanishing points

/-- A sampled point is clear when it misses the hidden point and every gate. -/
def
  Clear
    (hidden : F)
    (points : Fin gates → F)
    (point  : F)
  :
    Prop
  :=
    (pitfalls hidden points).eval point ≠ 0

/-- A clear point is not the hidden one. -/
theorem
  Clear.apart
    {point : F}
    (clear : Clear hidden points point)
  :
    point ≠ hidden
  :=
    fun same => clear (by simp [pitfalls, same])

/-- A clear point is off the gates. -/
theorem
  Clear.away
    {point : F}
    (clear : Clear hidden points point)
  :
    (vanishing points).eval point ≠ 0
  :=
    fun same => clear (by rw [pitfalls, Polynomial.eval_mul, same, mul_zero])

/-- A random table answers a query, drawn along with it, by an unclear point with chance at most
`(gates + 1) / |F|`. -/
theorem
  chance_unclear_le
    {Query  : Type}
    {Source : Type}
    [Fintype F]
    [Fintype Query]
    [DecidableEq Query]
    [Fintype Source]
    [Nonempty Source]
    (hidden : F)
    (points : Fin gates → F)
    (query  : Source → Query)
  :
    chance (fun draw : (Query → F) × Source => ¬ Clear hidden points (draw.1 (query draw.2))) ≤
      (gates + 1 : ℕ) / Fintype.card F
  :=
    by
    have monic := (Polynomial.monic_X_sub_C hidden).mul (Lagrange.nodal_monic (s := Finset.univ) (v := points))
    have degree : (pitfalls hidden points).natDegree ≤ gates + 1 :=
      by
      refine Polynomial.natDegree_mul_le.trans ?_
      simp [add_comm]
    refine chance_prod_le _ fun source => (chance_mono fun table => not_not.mp).trans ?_
    exact chance_root_le (query source) (fun _ => pitfalls hidden points) (fun _ => monic.ne_zero) fun _ => degree
