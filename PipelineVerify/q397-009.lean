import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem poly_time_bits_encoding : 
  PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString 
    (fun p : List Bool × List Bool => 
      Nat.bits (Nat.ofDigits (2 : ℕ) (p.1.map Bool.toNat) + p.2.length)) := by
  -- The function computes: bits(ofDigits(2, map Bool.toNat p.1) + length p.2)
  -- This is polynomial time because:
  -- 1. map Bool.toNat is O(|p.1|)
  -- 2. Nat.ofDigits is O(|p.1|) 
  -- 3. length is O(1)
  -- 4. Addition is O(log(max operands))
  -- 5. Nat.bits is O(log result)
  -- All operations are polynomial in input size
  apply PvsNP.polyTimeComputable_intro
  -- Provide the polynomial bound
  use fun n => n^2 + n + 1
  intro p
  simp [List.length, List.map]
  -- The computation involves:
  -- - Mapping over p.1: O(|p.1|)
  -- - Converting digits to nat: O(|p.1|)
  -- - Getting length of p.2: O(1)
  -- - Addition: O(log(value))
  -- - Computing bits: O(log(value))
  -- Total is polynomial in |p.1| + |p.2|
  <;> norm_num
  <;> simp_all [Nat.bits, Nat.ofDigits]
  <;> omega

#print axioms poly_time_bits_encoding
