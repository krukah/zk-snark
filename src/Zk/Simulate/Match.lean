import Zk.Bundle.Snark
import Zk.Simulate.Reveal
import Zk.Simulate.Values

variable
  {F       : Type}
  {G       : Type}
  {H       : Type}
  {Target  : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]
  {setup   : Setup F G H Target}
  {hidden  : F}
  {points  : Fin gates → F}
  {sample  : Circuit F gates wires → Four G → F}
  {circuit : Circuit F gates wires}
  {secret  : Fin wires → F}
  {base    : G}
  {outside : (vanishing points).eval hidden ≠ 0}
  {avoids  : Avoids hidden points sample circuit}

/-- At a point off the gates, the encoded values are the view's, completed with the quotient. -/
theorem
  encoded_completed
    {point    : F}
    {opened   : Four F}
    (masks    : Four (F × F))
    (distinct : Function.Injective points)
    (correct  : circuit.Satisfied secret)
    (away     : (vanishing points).eval point ≠ 0)
    (plain    : ∀ label, label ≠ .h →
      (encode points circuit secret (fun label => linear (masks label)) label).eval point = opened label)
    (label    : Label)
  :
    (encode points circuit secret (fun label => linear (masks label)) label).eval point =
      completed ((vanishing points).eval point) opened label
  :=
    by
    cases label
    · exact plain .a nofun
    · exact plain .b nofun
    · exact plain .c nofun
    · refine (quotient_value (masks := fun label => linear (masks label)) distinct correct away).trans ?_
      simp only [completed, plain .a nofun, plain .b nofun, plain .c nofun]

/-- At the hidden point, the encoded values are the first half of the view, completed. -/
theorem
  hidden_completed
    (masks    : Four (F × F))
    (distinct : Function.Injective points)
    (correct  : circuit.Satisfied secret)
    (label    : Label)
  :
    (encode points circuit secret (fun label => linear (masks label)) label).eval hidden =
      completed ((vanishing points).eval hidden) (view (base := base) secret outside avoids masks).1 label
  :=
    encoded_completed masks distinct correct outside
      (fun label plain => (view_hidden (outside := outside) (avoids := avoids) masks label plain).symm) label

/-- At the sampled point, the encoded values are the second half of the view, completed. -/
theorem
  sampled_completed
    (masks    : Four (F × F))
    (distinct : Function.Injective points)
    (correct  : circuit.Satisfied secret)
    (label    : Label)
  :
    let opened := (view (base := base) secret outside avoids masks).1
    let point := sample circuit fun label => completed ((vanishing points).eval hidden) opened label • base
    (encode points circuit secret (fun label => linear (masks label)) label).eval point =
      completed ((vanishing points).eval point) (view (base := base) secret outside avoids masks).2 label
  :=
    encoded_completed masks distinct correct (avoids _).2
      (fun label plain => (view_sampled (outside := outside) (avoids := avoids) masks label plain).symm) label

/-- Honest commitments seal the first half of the view, completed. -/
theorem
  commits_completed
    (trusted  : setup.Trusted hidden)
    (masks    : Four (F × F))
    (distinct : Function.Injective points)
    (correct  : circuit.Satisfied secret)
  :
    let opened := (view (base := setup.sealed 0) secret outside avoids masks).1
    (encode points circuit secret fun label => linear (masks label)).map setup.commit =
      fun label => completed ((vanishing points).eval hidden) opened label • setup.sealed 0
  :=
    funext fun label =>
      (commit_eq trusted _).trans (congrArg (· • setup.sealed 0) (hidden_completed masks distinct correct label))
