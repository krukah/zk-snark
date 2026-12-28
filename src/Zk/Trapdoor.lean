import Zk.Four

/-- The toxic waste: the hidden point and the three weights. -/
structure
  Trapdoor
    (F : Type)
  where
    hidden : F
    weight : Four F
