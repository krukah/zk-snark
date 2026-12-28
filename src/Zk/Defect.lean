import Mathlib.Algebra.Polynomial.Eval.Degree
import Zk.Label

variable
  {F      : Type}
  [Field F]
  {vanish : Polynomial F}
  {locked : Four (Polynomial F)}

/-- Zero exactly when the four polynomials satisfy the identity `a * b - c = h * vanish`. -/
noncomputable def
  defect
    (vanish : Polynomial F)
    (locked : Four (Polynomial F))
  :
    Polynomial F
  :=
    locked (.of .a) * locked (.of .b) - locked (.of .c) - locked .h * vanish

/-- With every polynomial under `cap` and the vanishing one under `span`, the defect stays under `2 cap + span`. -/
theorem
  defect_degree
    {cap     : ℕ}
    {span    : ℕ}
    (capped  : ∀ label, (locked label).natDegree ≤ cap)
    (spanned : vanish.natDegree ≤ span)
  :
    (defect vanish locked).natDegree ≤ 2 * cap + span
  :=
    by
    have product := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (capped (.of .a)) (capped (.of .b)))
    have quotient := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (capped .h) spanned)
    have third := capped (.of .c)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    all_goals omega
