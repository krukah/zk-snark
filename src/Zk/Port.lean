import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs
import Style

/-- The three ports of a gate: its left input `a`, its right input `b` and its output `c`. -/
inductive
  Port
  where
  | a
  | b
  | c
  deriving DecidableEq

/-- The three ports, listed. -/
instance
  Port.instFintype
  :
    Fintype Port
  where
    elems    := {.a, .b, .c}
    complete := fun port => by cases port <;> decide

/-- One item for each port. -/
abbrev
  Three
    (Item : Type)
  :
    Type
  :=
    Port → Item
