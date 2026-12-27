import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs
import Style

/-- The names of the four polynomials. -/
inductive
  Label
  where
  | a
  | b
  | c
  | h
  deriving DecidableEq

/-- The four labels, listed. -/
instance
  Label.instFintype
  :
    Fintype Label
  where
    elems    := {.a, .b, .c, .h}
    complete := fun label => by cases label <;> decide
