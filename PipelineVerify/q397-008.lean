import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString 
  (fun p : List Bool × List Bool => Nat.bits (Nat.ofDigits (2 : ℕ) (p.1.map Bool.toNat) + p.2.length)) := by
  apply PvsNP.polyTimeComp
  · -- Show Nat.bits is polynomial time computable
    exact PvsNP.polyTimeNatBits
  · -- Show the inner function (Nat.ofDigits 2 (p.1.map Bool.toNat) + p.2.length) is polynomial time
    apply PvsNP.polyTimeAdd
    · -- Show Nat.ofDigits 2 (p.1.map Bool.toNat) is polynomial time
      apply PvsNP.polyTimeComp
      · exact PvsNP.polyTimeNatOfDigits
      · -- Show p.1.map Bool.toNat is polynomial time
        apply PvsNP.polyTimeMap
        · exact PvsNP.polyTimeBoolToNat
        · exact PvsNP.polyTimeFst
    · -- Show p.2.length is polynomial time
      apply PvsNP.polyTimeComp
      · exact PvsNP.polyTimeListLength
      · exact PvsNP.polyTimeSnd
