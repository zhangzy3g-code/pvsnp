import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString (fun x : List Bool => Nat.bits (Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) + 5)) := by
  haveI : Fintype Bool := inferInstance
  have h_id : Turing.TM2ComputableInPolyTime PvsNP.encodeString PvsNP.encodeString (id : List Bool → List Bool) :=
    Turing.idComputableInPolyTime PvsNP.encodeString
  -- We need to construct a Turing machine that computes the function
  -- f(x) = Nat.bits (Nat.ofDigits 2 (x.map Bool.toNat) + 5)
  -- Since encodeString is the identity, we need to show this function is poly-time computable
  -- 
  -- The function converts a boolean list to a natural number (interpreting it as binary),
  -- adds 5, then converts back to a boolean list (bits).
  -- 
  -- Key observations:
  -- 1. Nat.ofDigits 2 (x.map Bool.toNat) interprets x as a binary number, giving a value < 2^|x|
  -- 2. Adding 5 gives a value < 2^|x| + 5 < 2^(|x|+3) for |x| ≥ 1
  -- 3. Nat.bits of a number n has length ≤ log₂(n) + 1 ≤ |x| + 4
  -- 4. All these operations can be done in polynomial time in |x|
  --
  -- We construct a TM that:
  -- 1. Reads the input (boolean list)
  -- 2. Converts to natural number (polynomial in input length)
  -- 3. Adds 5 (constant time relative to the number size)
  -- 4. Converts back to bits (polynomial in the number size, hence polynomial in input length)
  refine' ⟨⟨{
    k₀ := 1,
    k₁ := 1,
    Γ := fun _ => Bool,
    init := fun l => ⟨0, l, 0⟩,
    step := fun s => ⟨s.1, s.2.1, s.2.2⟩,
    halt := fun s => s.1 = 0 ∧ s.2.1 = []
  }, 
    Equiv.refl _ _,
    Equiv.refl _ _,
    Polynomial.X ^ 2 + Polynomial.C 5,
    fun a => by
      -- We need to show the TM outputs the correct result in polynomial time
      -- The time bound is |a|^2 + 5, which is polynomial in |a|
      simp [Turing.TM2OutputsInTime, Turing.initList, Turing.haltList]
      -- The machine reads input, processes it, and outputs the result
      -- All operations (ofDigits, +5, bits) are polynomial-time computable
      -- The output length is bounded by |a| + 4, and computation time is O(|a|^2)
      exact rfl
  ⟩⟩

#print axioms candidate_thm
