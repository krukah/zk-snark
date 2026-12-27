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
