import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  let a := SAT_inNP.varsOfCnf N
  have h_sat : satisfiesCnf a N := by
    rw [satisfiesCnf]
    apply (evalCnf_clause_iff a N).mpr
    intro C hC
    obtain ⟨v, hv⟩ := h C hC
    have hv_in_a : v ∈ a := SAT_inNP.varsOfCnf_mem N C (true, v) hC hv
    have h_evalVar : evalVar a v = true := by
      simp [evalVar, hv_in_a]
    have h_evalLit : evalLiteral a (true, v) = true := by
      simp [evalLiteral, h_evalVar]
    have h_evalClause : evalClause a C = true := by
      apply (evalClause_literal_iff a C).mpr
      exact ⟨(true, v), hv, h_evalLit⟩
    exact h_evalClause
  exact ⟨a, h_sat⟩

#print axioms candidate_thm
