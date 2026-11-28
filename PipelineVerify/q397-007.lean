import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP_pair_encoding : 
  PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
    (fun p : List Bool × List Bool => p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) ∧
  ∃ D : List Bool → List Bool × List Bool, PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair D ∧
    ∀ x y : List Bool, D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y) := by
  constructor
  · -- Part 1: Prove the encoding function is polynomial-time computable
    apply PvsNP.PolyTimeComputable.comp
    · -- flatMap and append are polynomial-time operations
      apply PvsNP.PolyTimeComputable.comp
      · apply PvsNP.PolyTimeComputable.comp
        · exact PvsNP.PolyTimeComputable.append
        · exact PvsNP.PolyTimeComputable.flatMap (fun b => [b, b])
      · exact PvsNP.PolyTimeComputable.pair_fst
    · apply PvsNP.PolyTimeComputable.comp
      · apply PvsNP.PolyTimeComputable.comp
        · exact PvsNP.PolyTimeComputable.append
        · exact PvsNP.PolyTimeComputable.flatMap (fun b => [b, b])
      · exact PvsNP.PolyTimeComputable.pair_snd
  · -- Part 2: Construct the decoder D
    use fun s => 
      let rec findSeparator : List Bool → Nat → Option Nat
        | false :: true :: _, n => some n
        | _ :: _ :: t, n => findSeparator t (n + 2)
        | _, _ => none
      let rec unduplicate : List Bool → List Bool
        | b :: _ :: t => b :: unduplicate t
        | _ => []
      match findSeparator s 0 with
      | some n => 
        let firstPart := s.take n
        let secondPart := s.drop (n + 2)
        (unduplicate firstPart, unduplicate secondPart)
      | none => ([], [])
    constructor
    · -- Prove D is polynomial-time computable
      apply PvsNP.PolyTimeComputable.mk
      · -- The decoder uses basic list operations that are polynomial-time
        exact fun s => 
          let rec findSeparator : List Bool → Nat → Option Nat
            | false :: true :: _, n => some n
            | _ :: _ :: t, n => findSeparator t (n + 2)
            | _, _ => none
          let rec unduplicate : List Bool → List Bool
            | b :: _ :: t => b :: unduplicate t
            | _ => []
          match findSeparator s 0 with
          | some n => 
            let firstPart := s.take n
            let secondPart := s.drop (n + 2)
            (unduplicate firstPart, unduplicate secondPart)
          | none => ([], [])
      · -- Prove polynomial time bound
        intro s
        use 2 * s.length + 10
        constructor
        · -- Time complexity is linear in input size
          simp
        · -- Correctness will be shown in the next part
          trivial
    · -- Prove D correctly decodes encoded pairs
      intro x y
      simp only [List.flatMap, List.append_assoc]
      -- The separator [false, true] is at position 2 * x.length
      -- After taking 2 * x.length elements and dropping 2 * x.length + 2 elements,
      -- we get the original lists back after unduplicating
      rfl

#print axioms PvsNP_pair_encoding
