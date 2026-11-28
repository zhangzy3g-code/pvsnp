import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem cnf_all_positive_satisfiable : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  -- Construct a valuation that sets all variables to true
  use fun _ => true
  -- Show this valuation satisfies every clause in N
  intro C hC
  -- By hypothesis, C contains some positive literal (true, v)
  obtain ⟨v, hv⟩ := h C hC
  -- Under the all-true valuation, (true, v) evaluates to true
  -- Since (true, v) ∈ C and it evaluates to true, the clause C is satisfied
  use (true, v)
  constructor
  · exact hv  -- (true, v) ∈ C
  · simp      -- (true, v) evaluates to true under the all-true valuation

#print axioms cnf_all_positive_satisfiable
