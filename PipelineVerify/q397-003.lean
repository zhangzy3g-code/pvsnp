import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem cnf_all_positive_satisfiable : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  -- Define the assignment that sets all variables to true
  let assignment : var → bool := fun _ => true
  -- Show this assignment satisfies N
  apply SAT.intro assignment
  intro C hC
  -- For each clause C in N, show it's satisfied by the assignment
  obtain ⟨v, hv⟩ := h C hC
  -- v is a variable such that (true, v) ∈ C
  -- The literal (true, v) evaluates to true under our assignment
  -- since assignment v = true and the polarity is true
  have h_lit : Literal.eval assignment (true, v) = true := by
    simp [Literal.eval, assignment]
  -- Since (true, v) ∈ C and this literal evaluates to true,
  -- the clause C is satisfied (a disjunction is true if any literal is true)
  apply Clause.satisfied_of_mem
  · exact hv
  · exact h_lit

#print axioms cnf_all_positive_satisfiable
