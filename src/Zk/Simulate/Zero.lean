import Zk.Simulate.Match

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
  {outside : (vanishing points).eval hidden ≠ 0}

/-- The real proof is the simulator's output on the view of the masks. -/
theorem
  simulated
    {blocks    : Circuit F gates wires → Blocks G H wires}
    {weight    : Four F}
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
    (distinct  : Function.Injective points)
    (correct   : circuit.Satisfied secret)
    (masks     : Four (F × F))
    (clear     : Clear hidden points
      (sample circuit ((encode points circuit secret fun label => linear (masks label)).map setup.commit)))
  :
    prove (snark setup points sample (bundleFrom blocks)) circuit secret (fun label => linear (masks label)) =
      simulate (setup.sealed 0) hidden weight points sample circuit ((blocks circuit).opened circuit)
        (view (base := setup.sealed 0) sample circuit secret outside masks)
  :=
    by
    set encoded := encode points circuit secret fun label => linear (masks label)
    have atHidden :=
      hidden_completed (base := setup.sealed 0) (sample := sample) (outside := outside) masks distinct correct
    have atPoint :=
      sampled_completed (base := setup.sealed 0) (outside := outside) masks distinct correct
        (clear_view trusted masks distinct correct clear)
    simp only [prove, simulate, snark]
    rw [commits_completed (sample := sample) (outside := outside) trusted masks distinct correct]
    congr 1
    · exact funext atPoint
    · exact funext fun label =>
        (reveal_value trusted (clear_view trusted masks distinct correct clear).1 (encoded label)).trans
          (by rw [atHidden, atPoint])
    · rw [
        eq_sub_of_add_eq (bundle_opened correct.2 _),
        bundle_value (published circuit),
        atHidden,
        atHidden,
        atHidden
      ]
      rfl
