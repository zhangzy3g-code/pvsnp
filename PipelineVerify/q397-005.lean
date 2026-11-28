import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

∀ (N : cnf) (C : clause) (v : var), (true, v) ∈ C → (false, v) ∈ C →
  (SAT (C :: N) ↔ SAT N) := by
  intro N C v h1 h2
  constructor
  · -- Forward direction: SAT (C :: N) → SAT N
    intro h
    -- If C :: N is satisfiable, then N is satisfiable
    -- Any assignment satisfying C :: N also satisfies N
    exact SAT_of_cons h
  · -- Backward direction: SAT N → SAT (C :: N)
    intro h
    -- If N is satisfiable, we need to show C :: N is satisfiable
    -- Since C contains both (true, v) and (false, v), C is always satisfied
    obtain ⟨assignment, hN⟩ := h
    use assignment
    constructor
    · -- Show C is satisfied by the assignment
      -- C contains both (true, v) and (false, v)
      -- If assignment v = true, then (true, v) is satisfied
      -- If assignment v = false, then (false, v) is satisfied
      -- Either way, C is satisfied
      have hC : satisfies_clause assignment C := by
        -- Since (true, v) ∈ C and (false, v) ∈ C
        -- At least one literal in C is satisfied by any assignment
        by_cases hv : assignment v = true
        · -- Case: assignment v = true
          -- Then (true, v) is satisfied
          have : satisfies_literal assignment (true, v) := by
            simp [satisfies_literal, hv]
          -- Since (true, v) ∈ C and it's satisfied, C is satisfied
          exact satisfies_clause_of_mem this h1
        · -- Case: assignment v = false
          -- Then (false, v) is satisfied
          have : satisfies_literal assignment (false, v) := by
            simp [satisfies_literal, hv]
          -- Since (false, v) ∈ C and it's satisfied, C is satisfied
          exact satisfies_clause_of_mem this h2
      exact hC
    · -- Show N is satisfied by the assignment
      exact hN
