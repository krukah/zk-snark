import Zk.Encode

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- Dividing by a monic divisor and multiplying back gives the polynomial again. -/
theorem
  quotient_mul
    {excess  : Polynomial F}
    {divisor : Polynomial F}
    (monic   : divisor.Monic)
    (divides : divisor ∣ excess)
  :
    excess = excess /ₘ divisor * divisor
  :=
    by
    have divided := Polynomial.modByMonic_add_div excess divisor
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd monic).mpr divides, zero_add, mul_comm] at divided
    exact divided.symm

/-- The concrete encoder obeys the first completeness law. -/
theorem
  encode_encodes
    {points   : Fin gates → F}
    (distinct : Function.Injective points)
  :
    Encodes (encode (wires := wires) points) (vanishing points)
  :=
    by
    intro circuit secret masks satisfied encoded
    have carries := encode_carries distinct circuit secret masks
    have monic : (vanishing points).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun gate _ => Polynomial.monic_X_sub_C (points gate)
    refine quotient_mul monic (Finset.prod_dvd_of_coprime ?_ fun gate _ => Polynomial.dvd_iff_isRoot.mpr ?_)
    · exact fun first _ second _ apart => Polynomial.pairwise_coprime_X_sub_C distinct apart
    · have correct := congrFun satisfied.1 gate
      obtain ⟨left, right, output⟩ := carries gate
      simp only [Pi.mul_apply] at correct
      rw [
        Polynomial.IsRoot,
        Polynomial.eval_sub,
        Polynomial.eval_mul,
        left,
        right,
        output,
        correct,
        sub_self
      ]
