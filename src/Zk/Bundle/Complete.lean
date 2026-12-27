import Mathlib.Tactic.Module
import Zk.Bundle
import Zk.Snark

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- A weighted sum over wires splits into one sum per weight. -/
theorem
  weighted_sum
    (secret : Fin wires → F)
    (left   : Fin wires → F)
    (right  : Fin wires → F)
    (output : Fin wires → F)
    (alpha  : F)
    (beta   : F)
    (gamma  : F)
  :
    ∑ index, secret index * (alpha * left index + beta * right index + gamma * output index) =
      alpha * ∑ index, secret index * left index + beta * ∑ index, secret index * right index +
        gamma * ∑ index, secret index * output index
  :=
    by
    rw [
      Finset.mul_sum,
      Finset.mul_sum,
      Finset.mul_sum,
      ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib
    ]
    exact Finset.sum_congr rfl fun index _ => by ring

/-- The bundle seals the weighted sum of the three masked polynomials at the hidden point. -/
theorem
  bundle_value
    {blocks  : Circuit F gates wires → Blocks G H wires}
    {base    : G}
    {paired  : H}
    {hidden  : F}
    {weight  : Four F}
    {points  : Fin gates → F}
    {circuit : Circuit F gates wires}
    (trusted : (blocks circuit).Trusted base paired hidden weight points circuit)
    (secret  : Fin wires → F)
    (masks   : Four (Polynomial F))
  :
    let encoded := encode points circuit secret masks
    bundleWith blocks circuit secret masks =
      (weight .a * (encoded .a).eval hidden + weight .b * (encoded .b).eval hidden +
        weight .c * (encoded .c).eval hidden) • base
  :=
    by
    simp only [
      bundleWith,
      trusted.wire,
      trusted.mask
    ]
    rw [
      sealed_mix,
      sealed_mix,
      sealed_mix
    ]
    simp only [smul_smul]
    rw [
      ← Finset.sum_smul,
      ← add_smul,
      ← add_smul,
      ← add_smul
    ]
    refine congrArg (fun scalar : F => scalar • base) ?_
    simp only [
      encode,
      masked,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      column_mulVec,
      weighted_sum
    ]
    ring

omit [AddCommGroup H] [Module F H] in
/-- With the public values folded back in, Peggy's bundle mixes the whole secret. -/
theorem
  bundle_opened
    {blocks   : Circuit F gates wires → Blocks G H wires}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (matching : circuit.Matches secret)
    (masks    : Four (Polynomial F))
  :
    bundleFrom blocks circuit secret masks + (blocks circuit).opened circuit = bundleWith blocks circuit secret masks
  :=
    by
    conv_rhs => rw [← matching.split]
    simp only [
      bundleFrom,
      bundleWith,
      Blocks.opened,
      Pi.add_apply,
      add_smul,
      Finset.sum_add_distrib
    ]
    abel
