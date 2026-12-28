import Zk.Carries
import Zk.Masked

variable
  {F       : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}
  {secret  : Fin wires → F}
  {masks   : Three (Polynomial F)}

/-- Interpolate what the secret puts on each port, with masks, then divide out the vanishing polynomial. -/
noncomputable def
  encode
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Three (Polynomial F))
  :
    Four (Polynomial F)
  :=
    let hidden := fun port => masked points (circuit.loads secret port) (masks port)
    fun
      | .of port => hidden port
      | .h       => (hidden .a * hidden .b - hidden .c) /ₘ vanishing points

/-- Fill in the quotient's value from the ports' three, given the vanishing polynomial's value. -/
def
  completed
    (vanish : F)
    (opened : Three F)
  :
    Four F
  :=
    fun
      | .of port => opened port
      | .h       => (opened .a * opened .b - opened .c) / vanish

/-- The honest encoding carries the secret, whatever the masks. -/
private theorem
  encode_carries
    (distinct : Function.Injective points)
  :
    Carries points circuit (encode points circuit secret masks) secret
  :=
    fun _ gate => masked_gate distinct _ _ gate

/-- A satisfying secret encodes with no defect: the vanishing polynomial divides exactly. -/
theorem
  encode_flawless
    (distinct : Function.Injective points)
    (correct  : circuit.Correct secret)
  :
    defect (vanishing points) (encode points circuit secret masks) = 0
  :=
    by
    let encoded := encode points circuit secret masks
    let excess := encoded (.of .a) * encoded (.of .b) - encoded (.of .c)
    have divides : vanishing points ∣ excess :=
      by
      refine Finset.prod_dvd_of_coprime ?_ fun gate _ => Polynomial.dvd_iff_isRoot.mpr ?_
      · exact fun first _ second _ apart => Polynomial.pairwise_coprime_X_sub_C distinct apart
      · have balance := congrFun correct gate
        simp_all [excess, encoded, encode_carries distinct _ gate]
    have divided := Polynomial.modByMonic_add_div excess (vanishing points)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd Lagrange.nodal_monic).mpr divides, zero_add, mul_comm] at divided
    exact sub_eq_zero.mpr divided.symm

/-- Off the gates' points, the ports' three values complete to all four. -/
theorem
  encode_completed
    {point    : F}
    (distinct : Function.Injective points)
    (correct  : circuit.Correct secret)
    (away     : (vanishing points).eval point ≠ 0)
  :
    (fun label => (encode points circuit secret masks label).eval point) =
      completed ((vanishing points).eval point) fun port => (encode points circuit secret masks (.of port)).eval point
  :=
    by
    have identity := congrArg (Polynomial.eval point) (encode_flawless (masks := masks) distinct correct)
    simp only [
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_zero
    ] at identity
    funext label
    cases label with
    | of port => rfl
    | h       => exact eq_div_of_mul_eq away (sub_eq_zero.mp identity).symm

/-- With linear masks, every encoded polynomial has degree at most two more than the number of gates. -/
theorem
  encode_degree
    (distinct : Function.Injective points)
    (short    : ∀ port, (masks port).natDegree ≤ 1)
    (label    : Label)
  :
    (encode points circuit secret masks label).natDegree ≤ gates + 2
  :=
    by
    have bounds := fun port => masked_degree distinct (circuit.loads secret port) (short port)
    cases label with
    | of port => exact (bounds port).trans (Nat.le_succ _)
    | h       =>
      have product := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (bounds .a) (bounds .b))
      have excess := (Polynomial.natDegree_sub_le _ _).trans (max_le product ((bounds .c).trans (by omega)))
      simp only [encode, Polynomial.natDegree_divByMonic _ Lagrange.nodal_monic, Lagrange.natDegree_nodal]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
