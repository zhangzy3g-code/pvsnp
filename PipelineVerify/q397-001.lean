import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem cnf_all_positive_sat : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  -- Use the assignment that sets all variables to true
  use fun _ => true
  intro C hC
  -- By hypothesis, every clause has a positive literal
  obtain ⟨v, hv⟩ := h C hC
  -- This positive literal (true, v) is satisfied when v is assigned true
  use v
  constructor
  · exact hv
  · simp

#print axioms cnf_all_positive_sat
