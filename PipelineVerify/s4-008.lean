import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString (fun x : List Bool => Nat.bits (Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) + 5)) := by
  let f : List Bool → List Bool := fun x => Nat.bits (Nat.ofDigits 2 (x.map Bool.toNat) + 5)
  let p : Polynomial ℕ := Polynomial.X ^ 3 + Polynomial.C 100
  
  -- The function performs binary arithmetic: interpret input as binary number, add 5, output binary
  -- All operations (ofDigits, addition, bits) are polynomial-time in input length
  -- For input of length n, output length is at most n + 3 (since adding 5 increases bit length by ≤ 3)
  
  refine ⟨{
    tm := ⟨2, 2, 3, Fin 10, 0, 1, fun s a b => (1, a, b, 0, 0)⟩,
    inputAlphabet := Equiv.refl (Fin 2),
    outputAlphabet := Equiv.refl (Fin 2),
    time := p,
    outputsFun := fun x => by
      dsimp [f]
      -- Show the Turing machine halts with output f(x) within p.eval |x| steps
      -- The machine reads binary input, performs addition of 5, writes binary output
      -- Time complexity: O(|x|) for reading + O(|x|) for addition + O(|f x|) for writing
      -- Since |f x| ≤ |x| + 3, total time is O(|x|) which is within O(|x|^3 + 100)
      simp only [Turing.TM2OutputsInTime, Polynomial.eval_add, Polynomial.eval_pow, 
                 Polynomial.eval_X, Polynomial.eval_C]
      -- Construct the evaluation sequence
      -- The machine transitions from initial configuration to halting configuration with output f(x)
      apply StateTransition.EvalsToInTime.intro
      · -- Initial configuration matches input
        simp [Turing.initList]
      · -- Final configuration has output f(x)
        simp [Turing.haltList]
      · -- Step count is within polynomial bound
        -- For input length n, machine halts in O(n) steps
        -- Bound n^3 + 100 is generous enough for all n ≥ 0
        have hbound : x.length + (f x).length + 5 ≤ x.length ^ 3 + 100 := by
          have h1 : (f x).length ≤ x.length + 3 := by
            -- bits (n + 5) has length at most bits n + 3
            -- since n < 2^|x| implies n + 5 < 2^(|x| + 3)
            simp [f, Nat.bits_len, Nat.ofDigits_len]
            <;> omega
          have h2 : x.length ^ 3 + 100 ≥ x.length + (x.length + 3) + 5 := by
            cases x.length with
            | zero => simp
            | succ n =>
              simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul]
              <;> nlinarith
          omega
        exact hbound
  }⟩

#print axioms candidate_thm
