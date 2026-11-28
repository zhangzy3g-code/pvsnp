import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  -- Use the assignment containing all variables in N
  use SAT_inNP.varsOfCnf N
  -- Need to show satisfiesCnf (SAT_inNP.varsOfCnf N) N
  rw [satisfiesCnf]
  -- Need evalCnf (SAT_inNP.varsOfCnf N) N = true
  rw [evalCnf_clause_iff]
  intro C hC
  -- Need evalClause (SAT_inNP.varsOfCnf N) C = true
  rw [evalClause_literal_iff]
  -- From hypothesis, get v such that (true, v) ∈ C
  obtain ⟨v, hv⟩ := h C hC
  use (true, v)
  constructor
  · exact hv
  · -- Need evalLiteral (SAT_inNP.varsOfCnf N) (true, v) = true
    rw [evalLiteral]
    rw [evalVar]
    -- Need decide (v ∈ SAT_inNP.varsOfCnf N) = true
    have hv_in : v ∈ SAT_inNP.varsOfCnf N := by
      apply SAT_inNP.varsOfCnf_mem
      exact ⟨hv, hC⟩
    rw [hv_in]
    simp

#print axioms candidate_thm
