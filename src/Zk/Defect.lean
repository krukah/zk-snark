import Mathlib.Algebra.Polynomial.Roots
import Zk.Four

/-- Zero exactly when the four polynomials satisfy the identity. -/
noncomputable def
  defect
    {F      : Type}
    [Field F]
    (vanish : Polynomial F)
    (locked : Four (Polynomial F))
  :
    Polynomial F
  :=
    locked .a * locked .b - locked .c - locked .h * vanish

/-- A nonzero defect has at most as many roots as its degree. -/
theorem
  unlucky
    {F      : Type}
    [Field F]
    {vanish : Polynomial F}
    {locked : Four (Polynomial F)}
  :
    (defect vanish locked).roots.card ≤ (defect vanish locked).natDegree
  :=
    Polynomial.card_roots' _

/-- With every polynomial under `cap` and the vanishing one under `span`, the defect stays under `2 cap + span`. -/
theorem
  defect_degree
    {F       : Type}
    [Field F]
    {vanish  : Polynomial F}
    {locked  : Four (Polynomial F)}
    {cap     : ℕ}
    {span    : ℕ}
    (capped  : ∀ label, (locked label).natDegree ≤ cap)
    (spanned : vanish.natDegree ≤ span)
  :
    (defect vanish locked).natDegree ≤ 2 * cap + span
  :=
    by
    have product := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (capped .a) (capped .b))
    have quotient := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (capped .h) spanned)
    have third := capped .c
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    all_goals omega
