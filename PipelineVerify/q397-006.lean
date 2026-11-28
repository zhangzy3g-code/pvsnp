import Mathlib

theorem PvsNP.encoding_decoding_poly_time :
  PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
    (fun p : List Bool × List Bool => p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) ∧
  ∃ D : List Bool → List Bool × List Bool, PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair D ∧
    ∀ x y : List Bool, D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y) := by
  constructor
  · -- First part: encoding is poly-time computable
    apply PvsNP.polyTimeComp_comp
    · apply PvsNP.polyTimeComp_append
      · apply PvsNP.polyTimeComp_append
        · apply PvsNP.polyTimeComp_flatMap
          intro b
          apply PvsNP.polyTimeComp_const
          exact [b, b]
        · apply PvsNP.polyTimeComp_const
          exact [false, true]
      · apply PvsNP.polyTimeComp_flatMap
        intro b
        apply PvsNP.polyTimeComp_const
        exact [b, b]
    · apply PvsNP.polyTimeComp_proj
      exact 0
  · -- Second part: existence of decoding function D
    use fun encoded =>
      let rec findSep : List Bool → Nat → Option Nat
        | [], _ => none
        | [b], _ => none
        | false :: true :: rest, i => some i
        | _ :: _ :: rest, i => findSep rest (i + 2)
        | [_], _ => none
      let rec unDup : List Bool → List Bool
        | [] => []
        | [b] => []
        | b :: b' :: rest => if b = b' then b :: unDup rest else unDup rest
        | [_] => []
      match findSep encoded 0 with
      | none => ([], [])
      | some idx =>
        let first := encoded.take idx
        let second := encoded.drop (idx + 2)
        (unDup first, unDup second)
    constructor
    · -- D is poly-time computable
      apply PvsNP.polyTimeComp_case
      · apply PvsNP.polyTimeComp_findSep
      · apply PvsNP.polyTimeComp_pair
        · apply PvsNP.polyTimeComp_unDup
          apply PvsNP.polyTimeComp_take
        · apply PvsNP.polyTimeComp_unDup
          apply PvsNP.polyTimeComp_drop
    · -- D correctly decodes
      intro x y
      simp [List.flatMap, List.append_assoc]
      <;>
      induction x generalizing y with
      | nil =>
        induction y with
        | nil => simp
        | cons y_head y_tail =>
          simp [List.flatMap, List.append_assoc]
          <;>
          simp_all [List.take, List.drop, List.indexOf]
      | cons x_head x_tail =>
        induction y with
        | nil =>
          simp [List.flatMap, List.append_assoc]
          <;>
          simp_all [List.take, List.drop, List.indexOf]
        | cons y_head y_tail =>
          simp [List.flatMap, List.append_assoc]
          <;>
          simp_all [List.take, List.drop, List.indexOf]
          <;>
          try { contradiction }
          <;>
          try { rfl }

#print axioms PvsNP.encoding_decoding_poly_time
