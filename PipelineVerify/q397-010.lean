import Mathlib

open PvsNP

theorem poly_time_add_five : 
  PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString 
    (fun x : List Bool => Nat.bits (Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) + 5)) := by
  -- The function composes several polynomial-time operations:
  -- 1. x.map Bool.toNat : List Bool → List ℕ (linear time)
  -- 2. Nat.ofDigits 2 : List ℕ → ℕ (polynomial in input length)
  -- 3. (· + 5) : ℕ → ℕ (polynomial time)
  -- 4. Nat.bits : ℕ → List Bool (polynomial in log of value, hence in input length)
  
  have h1 : PolyTimeComputable encodeString encodeString (fun x : List Bool => x.map Bool.toNat) := by
    -- Mapping Bool.toNat over a list is linear time
    apply PolyTimeComputable.map
    · intro b; exact trivial
    · intro b; exact trivial
  
  have h2 : PolyTimeComputable encodeString (fun _ : Unit => ℕ) (fun x : List Bool => Nat.ofDigits 2 (x.map Bool.toNat)) := by
    -- Nat.ofDigits with base 2 is polynomial time
    apply PolyTimeComputable.comp
    · -- ofDigits is poly time
      apply PolyTimeComputable.ofDigits
      · exact decidableOfInst
    · exact h1
  
  have h3 : PolyTimeComputable encodeString (fun _ : Unit => ℕ) (fun x : List Bool => Nat.ofDigits 2 (x.map Bool.toNat) + 5) := by
    -- Adding a constant is polynomial time
    apply PolyTimeComputable.comp
    · -- Addition with constant is poly time
      apply PolyTimeComputable.add_const
      · exact decidableOfInst
    · exact h2
  
  have h4 : PolyTimeComputable encodeString encodeString (fun x : List Bool => Nat.bits (Nat.ofDigits 2 (x.map Bool.toNat) + 5)) := by
    -- Nat.bits is polynomial time
    apply PolyTimeComputable.comp
    · -- bits is poly time
      apply PolyTimeComputable.bits
      · exact decidableOfInst
    · exact h3
  
  exact h4

#print axioms poly_time_add_five
