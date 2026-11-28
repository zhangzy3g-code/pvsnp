import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ (N : cnf) (C : clause) (v : var), (true, v) ∈ C → (false, v) ∈ C →
  (SAT (C :: N) ↔ SAT N) := by
  intro N C v htrue hfalse
  constructor
  · -- Forward direction: SAT (C :: N) → SAT N
    intro hSAT
    rcases hSAT with ⟨a, ha⟩
    have hN : evalCnf a N = true := by
      have hCnN : evalCnf a (C :: N) = true := ha
      have h_all : ∀ D, D ∈ C :: N → evalClause a D = true := (evalCnf_clause_iff a (C :: N)).mp hCnN
      intro D hD
      have hD' : D ∈ C :: N := List.mem_cons_of_mem C hD
      exact h_all D hD'
    exact ⟨a, hN⟩
  · -- Backward direction: SAT N → SAT (C :: N)
    intro hSAT
    rcases hSAT with ⟨a, ha⟩
    have hC : evalClause a C = true := by
      -- Since (true, v) ∈ C and (false, v) ∈ C, at least one literal is true
      by_cases hv : v ∈ a
      · -- Case: v ∈ a
        have hvv : evalVar a v = true := decide_eq_true hv
        have hlit : evalLiteral a (true, v) = true := by simp only [evalLiteral, hvv, decide_true]
        exact (evalClause_literal_iff a C).mpr ⟨(true, v), htrue, hlit⟩
      · -- Case: v ∉ a
        have hvv : evalVar a v = false := decide_eq_false hv
        have hlit : evalLiteral a (false, v) = true := by simp only [evalLiteral, hvv, decide_false]
        exact (evalClause_literal_iff a C).mpr ⟨(false, v), hfalse, hlit⟩
    have hCnN : evalCnf a (C :: N) = true := by
      rw [evalCnf_clause_iff]
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD'
      · -- D = C
        exact hC
      · -- D ∈ N
        have hD'' : evalClause a D = true := (evalCnf_clause_iff a N).mp ha D hD'
        exact hD''
    exact ⟨a, hCnN⟩

#print axioms candidate_thm
