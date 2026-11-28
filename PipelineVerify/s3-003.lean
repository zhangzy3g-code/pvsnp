import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : ∀ (N : cnf) (C : clause) (v : var), (true, v) ∈ C → (false, v) ∈ C →
  (SAT (C :: N) ↔ SAT N) := by
  intro N C v htrue hfalse
  apply Iff.intro
  · -- Forward direction: SAT (C :: N) → SAT N
    intro h
    rcases h with ⟨a, ha⟩
    have hCnf : evalCnf a (C :: N) = true := ha
    have hN : evalCnf a N = true := by
      have h1 : evalCnf a (C :: N) = evalClause a C ∧ evalCnf a N := by
        rw [evalCnf_app_iff]
      rw [h1] at hCnf
      exact hCnf.2
    exact ⟨a, hN⟩
  · -- Reverse direction: SAT N → SAT (C :: N)
    intro h
    rcases h with ⟨a, ha⟩
    have hN : evalCnf a N = true := ha
    have hC : evalClause a C = true := by
      -- C contains both (true, v) and (false, v), so it's always satisfied
      have h1 : evalClause a C = true ↔ ∃ l, l ∈ C ∧ evalLiteral a l = true := evalClause_literal_iff a C
      rw [h1]
      -- Either v ∈ a or v ∉ a
      by_cases hv : v ∈ a
      · -- Case: v ∈ a, so (true, v) is satisfied
        use (true, v)
        constructor
        · exact htrue
        · -- evalLiteral a (true, v) = decide (evalVar a v = true)
          have h2 : evalVar a v = true := by
            rw [evalVar]
            simp [hv]
          simp [evalLiteral, h2]
      · -- Case: v ∉ a, so (false, v) is satisfied
        use (false, v)
        constructor
        · exact hfalse
        · -- evalLiteral a (false, v) = decide (evalVar a v = false)
          have h2 : evalVar a v = false := by
            rw [evalVar]
            simp [hv]
          simp [evalLiteral, h2]
    have hCnf : evalCnf a (C :: N) = true := by
      have h1 : evalCnf a (C :: N) = evalClause a C ∧ evalCnf a N := by
        rw [evalCnf_app_iff]
      rw [h1]
      exact ⟨hC, hN⟩
    exact ⟨a, hCnf⟩

#print axioms candidate_thm
