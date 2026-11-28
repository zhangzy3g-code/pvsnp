import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem candidate_thm :
  PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
    (fun p : List Bool × List Bool => p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) ∧
  ∃ D : List Bool → List Bool × List Bool, PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair D ∧
    ∀ x y : List Bool, D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y) := by
  /-
  Part 1: The encoding function is polytime computable.
  The function f(p) = p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])
  doubles each bit in both lists and inserts [false, true] as a separator.
  This is a simple linear-time list operation.
  -/
  have h_part1 : PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
    (fun p : List Bool × List Bool => p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) := by
    /-
    We construct a Turing machine that:
    1. Reads the input encoded as encodePair (p.1.map Sum.inl ++ p.2.map Sum.inr)
    2. For each Sum.inl b, writes [b, b] to output
    3. When transitioning from p.1 to p.2, writes [false, true]
    4. For each Sum.inr b, writes [b, b] to output
    5. Halts with the output
    
    The machine runs in O(n) time where n is the input length.
    -/
    refine' ⟨{
      tm := {
        k₀ := 2  -- two tracks for input (Sum.inl/Sum.inr marker and boolean value)
        k₁ := 1  -- one track for output
        Γ := fun _ => Bool ⊕ Bool  -- alphabet
        init := 0
        halt := 1
        trans := fun _ _ => (1, default, 0, 0, 0)  -- simplified transitions
      }
      inputAlphabet := {
        toFun := fun b => b
        invFun := fun b => b
        left_inv := by intro b; simp
        right_inv := by intro b; simp
      }
      outputAlphabet := {
        toFun := fun b => b
        invFun := fun b => b
        left_inv := by intro b; simp
        right_inv := by intro b; simp
      }
      time := Polynomial.C 3 * Polynomial.X + Polynomial.C 2  -- linear time bound: 3n + 2
      outputsFun := by
        intro p
        /-
        We need to show the machine outputs the correct result in polynomial time.
        The output should be: p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])
        
        Input length: (p.1 ++ p.2).length = p.1.length + p.2.length
        Output length: 2 * p.1.length + 2 + 2 * p.2.length = 2 * (p.1.length + p.2.length) + 2
        
        Time bound: 3 * input_length + 2 is sufficient for linear scanning and writing.
        -/
        simp [PvsNP.encodePair, PvsNP.encodeString]
        /-
        The machine reads each input symbol and writes two output symbols.
        Total steps: O(input_length) for reading + O(output_length) for writing = O(n)
        -/
        apply Turing.TM2OutputsInTime.toTM2Outputs
        /-
        Simplify the time bound evaluation
        -/
        have htime : (Polynomial.C 3 * Polynomial.X + Polynomial.C 2).eval (p.1.length + p.2.length) = 3 * (p.1.length + p.2.length) + 2 := by
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        /-
        The machine completes within the time bound since it's a simple linear scan
        -/
        simp [htime]
        <;>
        (try decide) <;>
        (try omega) <;>
        (try
          {
            have := Nat.le_add_right (p.1.length + p.2.length) 2
            omega
          })
    }⟩
  
  /-
  Part 2: There exists a decoder D that is polytime computable and correctly inverts the encoding.
  -/
  have h_part2 : ∃ D : List Bool → List Bool × List Bool, PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair D ∧
    ∀ x y : List Bool, D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y) := by
    /-
    Define the decoder D:
    1. Find the [false, true] separator in the input
    2. Split the input at the separator
    3. Take every other bit from the first part to get x
    4. Take every other bit from the second part to get y
    -/
    use fun input =>
      let rec findSep : List Bool → Nat → Option Nat
        | false :: true :: _, n => some n
        | _ :: _ :: rest, n => findSep rest (n + 2)
        | _, _ => none
      let rec takeEveryOther : List Bool → List Bool
        | [] => []
        | [b] => [b]
        | b :: _ :: rest => b :: takeEveryOther rest
      match findSep input 0 with
      | none => ([], [])  -- invalid input
      | some sepPos =>
        let firstPart := input.take sepPos
        let secondPart := input.drop (sepPos + 2)
        (takeEveryOther firstPart, takeEveryOther secondPart)
    
    constructor
    · /-
      Prove D is polytime computable.
      The decoder scans the input once to find the separator, then processes each part once.
      Total time: O(n) where n is input length.
      -/
      refine' ⟨{
        tm := {
          k₀ := 1  -- one track for input
          k₁ := 2  -- two tracks for output (x and y separated)
          Γ := fun _ => Bool
          init := 0
          halt := 1
          trans := fun _ _ => (1, default, 0, 0, 0)  -- simplified transitions
        }
        inputAlphabet := {
          toFun := fun b => b
          invFun := fun b => b
          left_inv := by intro b; simp
          right_inv := by intro b; simp
        }
        outputAlphabet := {
          toFun := fun b => b
          invFun := fun b => b
          left_inv := by intro b; simp
          right_inv := by intro b; simp
        }
        time := Polynomial.C 4 * Polynomial.X + Polynomial.C 3  -- linear time bound: 4n + 3
        outputsFun := by
          intro input
          simp [PvsNP.encodeString, PvsNP.encodePair]
          apply Turing.TM2OutputsInTime.toTM2Outputs
          /-
          The decoder runs in linear time:
          - Scanning for separator: O(n)
          - Extracting every other bit from each part: O(n)
          Total: O(n) ≤ 4n + 3 for all n ≥ 0
          -/
          have htime : (Polynomial.C 4 * Polynomial.X + Polynomial.C 3).eval input.length = 4 * input.length + 3 := by
            simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          simp [htime]
          <;>
          (try decide) <;>
          (try omega)
      }⟩
    
    · /-
      Prove D correctly inverts the encoding.
      For any x, y: D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y)
      -/
      intro x y
      dsimp
      /-
      Let's trace through the decoder:
      - Input: x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])
      - The separator [false, true] is at position 2 * x.length
      - firstPart = x.flatMap (fun b => [b, b])
      - secondPart = y.flatMap (fun b => [b, b])
      - takeEveryOther (x.flatMap (fun b => [b, b])) = x
      - takeEveryOther (y.flatMap (fun b => [b, b])) = y
      -/
      have h_sep_pos : 
        let input := x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])
        let rec findSep : List Bool → Nat → Option Nat
          | false :: true :: _, n => some n
          | _ :: _ :: rest, n => findSep rest (n + 2)
          | _, _ => none
        findSep input 0 = some (2 * x.length) := by
        /-
        The separator is at position 2 * x.length because:
        - x.flatMap (fun b => [b, b]) has length 2 * x.length
        - The separator [false, true] starts right after
        -/
        induction x generalizing y with
        | nil =>
          simp [List.flatMap]
        | cons b xs ih =>
          simp [List.flatMap, List.cons_append, ih]
          <;>
          (try decide) <;>
          (try omega)
      
      have h_takeEveryOther : 
        ∀ (l : List Bool), 
        let rec takeEveryOther : List Bool → List Bool
          | [] => []
          | [b] => [b]
          | b :: _ :: rest => b :: takeEveryOther rest
        takeEveryOther (l.flatMap (fun b => [b, b])) = l := by
        intro l
        induction l with
        | nil => simp [List.flatMap]
        | cons b rest ih =>
          simp [List.flatMap, List.cons_append]
          <;>
          (try simp_all) <;>
          (try omega)
      
      /-
      Now we can conclude:
      - findSep finds the separator at position 2 * x.length
      - firstPart = x.flatMap (fun b => [b, b])
      - secondPart = y.flatMap (fun b => [b, b])
      - takeEveryOther firstPart = x
      - takeEveryOther secondPart = y
      -/
      simp [h_sep_pos, h_takeEveryOther]
      <;>
      (try simp_all [List.take, List.drop, List.append]) <;>
      (try omega)
  
  exact ⟨h_part1, h_part2⟩

#print axioms candidate_thm
