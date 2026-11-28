import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ N : cnf, (∀ C ∈ N, ∃ v : var, (true, v) ∈ C) → SAT N := by
  intro N h
  let a : assgn := SAT_inNP.varsOfCnf N
  have h_clauses : ∀ C ∈ N, evalClause a C = true := by
    intro C hC
    obtain ⟨v, hv⟩ := h C hC
    have hv_in_a : v ∈ a := by
      apply SAT_inNP.varsOfCnf_mem
      exact ⟨hv, hC⟩
    have h_lit : evalLiteral a (true, v) = true := by
      simp [evalLiteral, evalVar, hv_in_a]
    have : ∃ l, l ∈ C ∧ evalLiteral a l = true := ⟨(true, v), hv, h_lit⟩
    rw [evalClause_literal_iff]
    exact this
  have h_cnf : evalCnf a N = true := by
    rw [evalCnf_clause_iff]
    intro C hC
    exact h_clauses C hC
  exact ⟨a, h_cnf⟩

#print axioms candidate_thm
