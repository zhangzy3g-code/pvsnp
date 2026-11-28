import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  -- We need to show SAT N, which means ∃ a : assgn, satisfiesCnf a N
  -- Our witness will be the list of all variables in N
  let vars := SAT_inNP.varsOfCnf N
  use vars
  -- Now we need to show satisfiesCnf vars N, which means evalCnf vars N = true
  rw [satisfiesCnf]
  -- By evalCnf_clause_iff, this is equivalent to ∀ C, C ∈ N → evalClause vars C = true
  rw [evalCnf_clause_iff]
  intro C hC
  -- From h, we know ∃ v : var, (true, v) ∈ C
  obtain ⟨v, hv⟩ := h C hC
  -- We need to show evalClause vars C = true
  rw [evalClause_literal_iff]
  -- We need to show ∃ l, l ∈ C ∧ evalLiteral vars l = true
  use (true, v)
  constructor
  · exact hv
  · -- We need to show evalLiteral vars (true, v) = true
    rw [evalLiteral]
    -- evalLiteral vars (true, v) = decide (evalVar vars v = true)
    rw [evalVar]
    -- evalVar vars v = decide (v ∈ vars)
    -- Since v ∈ C and C ∈ N, by varsOfCnf_mem, v ∈ vars
    have hv_in_vars : v ∈ vars := SAT_inNP.varsOfCnf_mem hv hC
    simp [hv_in_vars]

#print axioms candidate_thm
