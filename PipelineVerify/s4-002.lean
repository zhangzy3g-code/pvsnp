import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ (N : cnf) (C : clause) (v : var), (true, v) ∈ C → (false, v) ∈ C →
  (SAT (C :: N) ↔ SAT N) := by
  intro N C v htv hfv
  constructor
  · -- Forward: SAT (C :: N) → SAT N
    intro hSAT
    rcases hSAT with ⟨a, ha⟩
    use a
    rw [satisfiesCnf] at ha ⊢
    rw [evalCnf_clause_iff] at ha
    rw [evalCnf_clause_iff]
    intro D hD
    exact ha D (List.mem_cons_of_mem C hD)
  · -- Backward: SAT N → SAT (C :: N)
    intro hSAT
    rcases hSAT with ⟨a, ha⟩
    use a
    rw [satisfiesCnf] at ha ⊢
    rw [evalCnf_clause_iff] at ha
    rw [evalCnf_clause_iff]
    intro D hD
    cases List.mem_cons.mp hD with
    | inl hDC =>
      -- D = C, need to show evalClause a C = true
      rw [hDC]
      by_cases hv : v ∈ a
      · -- v ∈ a, so (true, v) is satisfied
        have hvv : evalVar a v = true := decide_eq_true hv
        have hlit : evalLiteral a (true, v) = true := by simp [evalLiteral, hvv]
        exact (evalClause_literal_iff a C).mpr ⟨(true, v), htv, hlit⟩
      · -- v ∉ a, so (false, v) is satisfied
        have hvv : evalVar a v = false := decide_eq_false hv
        have hlit : evalLiteral a (false, v) = true := by simp [evalLiteral, hvv]
        exact (evalClause_literal_iff a C).mpr ⟨(false, v), hfv, hlit⟩
    | inr hDN =>
      -- D ∈ N, so evalClause a D = true by ha
      exact ha D hDN

#print axioms candidate_thm
