import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem cnf_all_positive_sat : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  -- Define the assignment that sets all variables to true
  let assignment : var → Bool := λ _ => true
  -- Show this assignment satisfies N
  apply SAT.intro assignment
  intro C hC
  -- For any clause C in N, we know there exists a positive literal
  obtain ⟨v, hv⟩ := h C hC
  -- This positive literal (true, v) is in C
  -- Under our assignment, it evaluates to true
  -- Therefore C is satisfied
  exact ⟨v, hv, by simp [assignment]⟩

#print axioms cnf_all_positive_sat
