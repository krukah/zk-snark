import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Zk.Breach
import Zk.Chance
import Zk.Groups.Faithful

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]
  {groups : Groups F G H Target}
  {hidden : F}

/-- The strong Diffie–Hellman goal: a point, and the sealed inverse of its distance from `hidden`. -/
def
  Groups.Solves
    (groups : Groups F G H Target)
    (hidden : F)
    (answer : F × G)
  :
    Prop
  :=
    hidden ≠ answer.1 ∧ answer.2 = (hidden - answer.1)⁻¹ • groups.base

/-- Every breach that breaks the setup gives away a strong Diffie–Hellman answer. -/
private theorem
  Groups.Faithful.solves
    {breach   : Breach F G}
    (faithful : groups.Faithful)
    (breaks   : breach.Breaks (groups.setup hidden))
  :
    groups.Solves hidden breach.answer
  :=
    by
    obtain ⟨differ, lower, upper⟩ := breaks
    rw [faithful.verify_iff] at lower upper
    have scaled :
        (breach.upper - breach.lower) • groups.base
          = (hidden - breach.point) • (breach.first - breach.second) :=
      by linear_combination (norm := module) lower - upper
    have apart : hidden - breach.point ≠ 0 :=
      by
      intro same
      rw [same, zero_smul] at scaled
      exact (smul_ne_zero (sub_ne_zero.mpr differ.symm) faithful.based) scaled
    refine ⟨sub_ne_zero.mp apart, ?_⟩
    rw [
      Breach.answer,
      eq_inv_smul_iff₀ apart,
      smul_comm,
      ← scaled,
      inv_smul_smul₀ (sub_ne_zero.mpr differ.symm)
    ]

/-- Binding: over a uniform hidden point, whoever opens one commit to two values wins no more often than the strong
Diffie–Hellman solver built from the same breach. -/
theorem
  Groups.binding
    [Fintype F]
    (faithful : groups.Faithful)
    (breaker  : Setup F G H Target → Breach F G)
  :
    chance (fun hidden => (breaker (groups.setup hidden)).Breaks (groups.setup hidden)) ≤
      chance (fun hidden => groups.Solves hidden (breaker (groups.setup hidden)).answer)
  :=
    chance_mono fun _ => faithful.solves
