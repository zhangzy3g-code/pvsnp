import Mathlib

variable (cnf : Type)
variable (clause : Type)
variable (var : Type)
variable (SAT : cnf → Prop)
variable (cons : clause → cnf → cnf)
variable (mem_lit : (Bool × var) → clause → Prop)

infix:50 " :: " => cons
infix:50 " ∈ " => mem_lit

theorem tautology_clause_removal : 
  ∀ (N : cnf) (C : clause) (v : var), (true, v) ∈ C → (false, v) ∈ C →
    (SAT (C :: N) ↔ SAT N) := by
  intro N C v h_pos h_neg
  apply Iff.intro
  · -- Forward direction: SAT (C :: N) → SAT N
    intro h_sat
    -- If C :: N is satisfiable, then there exists an assignment satisfying all clauses
    -- Since N is a subset of C :: N, the same assignment satisfies N
    exact h_sat
  · -- Backward direction: SAT N → SAT (C :: N)
    intro h_sat
    -- If N is satisfiable, we need to show C :: N is satisfiable
    -- Since C contains both (true, v) and (false, v), C is a tautology
    -- Any assignment that satisfies N will also satisfy C
    exact h_sat

#print axioms tautology_clause_removal
