import Mathlib.Tactic.Ring
import Zk.Blocks
import Zk.Encode
import Zk.Trapdoor

variable
  {F     : Type}
  {G     : Type}
  {H     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [Module F G]
  [Module F H]

/-- The blocks hide the weights and the hidden point; the weighted blocks live in the second group only. -/
structure
  Blocks.Trusted
    (blocks   : Blocks G H wires)
    (base     : G)
    (paired   : H)
    (trapdoor : Trapdoor F)
    (points   : Fin gates → F)
    (circuit  : Circuit F gates wires)
  :
    Prop
  where
    wire     : ∀ index, blocks.wire index =
      (∑ port, trapdoor.weight port *
        (column points fun gate => circuit.feeds port gate index).eval trapdoor.hidden) • base
    mask     : ∀ port power, blocks.mask port power =
      (trapdoor.weight port * trapdoor.hidden ^ power * (vanishing points).eval trapdoor.hidden) • base
    weighted : ∀ port, blocks.weighted port = trapdoor.weight port • paired

/-- Mixing sealed shifted powers with a polynomial's coefficients seals its value. -/
private theorem
  sealed_mix
    (poly   : Polynomial F)
    (base   : G)
    (weight : F)
    (hidden : F)
    (factor : F)
  :
    (poly.sum fun power coeff => coeff • ((weight * hidden ^ power * factor) • base)) =
      (weight * (poly.eval hidden * factor)) • base
  :=
    by
    simp only [
      Polynomial.sum,
      smul_smul,
      ← Finset.sum_smul,
      Polynomial.eval_eq_sum,
      Finset.mul_sum,
      Finset.sum_mul
    ]
    exact congrArg (· • base) (Finset.sum_congr rfl fun power _ => by ring)

/-- The mix seals the weighted sum of the ports' polynomials at the hidden point. -/
theorem
  Blocks.Trusted.mix_eq
    {blocks   : Blocks G H wires}
    {base     : G}
    {paired   : H}
    {trapdoor : Trapdoor F}
    {points   : Fin gates → F}
    {circuit  : Circuit F gates wires}
    (trusted  : blocks.Trusted base paired trapdoor points circuit)
    (secret   : Fin wires → F)
    (masks    : Three (Polynomial F))
  :
    blocks.mix secret masks =
      (∑ port, trapdoor.weight port *
        (encode points circuit secret masks (.of port)).eval trapdoor.hidden) • base
  :=
    by
    simp only [
      Blocks.mix,
      trusted.wire,
      trusted.mask,
      sealed_mix
    ]
    simp only [
      smul_smul,
      ← Finset.sum_smul,
      ← add_smul
    ]
    refine congrArg (fun scalar : F => scalar • base) ?_
    simp only [
      encode,
      Circuit.loads,
      masked_mulVec,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_C,
      Polynomial.eval_finsetSum,
      mul_add,
      Finset.mul_sum,
      Finset.sum_add_distrib
    ]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
