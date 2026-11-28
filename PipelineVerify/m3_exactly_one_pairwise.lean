/-
  Gemini 新补库模板 — B 族外延：m3_exactly_one_pairwise（权重 2）
  适用题 key：m3_exactly_one_pairwise（以及 pairwise AMO 变体）
  开发期精简 import：import PvsNP.Defs / import CookLevin
  终验与提交 import：import Mathlib / import PvsNP.Defs / import CookLevin

  说明：
  1. 100% 自有编写：对 `vs` 做结构归纳直接证 `amoPairwiseClauses` ↔ `(vs.filter (evalVar a)).length ≤ 1`，
     无需 `vs.Nodup` 假设；与 `aloClause` 拼合即得 `length = 1`。
  2. 零重型 Mathlib 依赖，编译极快。
  3. 终验前按放题快照逐字核对 pairwise 生成顺序（嵌套 map / flatMap / 索引对）并做微调。
-/

import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

namespace PvsNP.Units.m3_exactly_one_pairwise

/-! ### 1. 编码定义 -/

/-- 至少一个为真子句 -/
def aloClause (vs : List Nat) : List (Bool × Nat) :=
  vs.map (fun v => (true, v))

/-- 两两互斥（至多一个为真）子句组 -/
def amoPairwiseClauses : List Nat → List (List (Bool × Nat))
  | [] => []
  | v :: vs => vs.map (fun w => [(false, v), (false, w)]) ++ amoPairwiseClauses vs

/-- 恰好一个为真（Pairwise 编码） -/
def exactlyOnePairwise (vs : List Nat) : List (List (Bool × Nat)) :=
  aloClause vs :: amoPairwiseClauses vs

/-! ### 2. Adapter 引理（待 Muse 按 PvsNP.Defs / CookLevin 实库接口核对） -/

lemma evalCnf_append (a : List Nat) (N₁ N₂ : List (List (Bool × Nat))) :
    evalCnf a (N₁ ++ N₂) = (evalCnf a N₁ && evalCnf a N₂) := by
  induction N₁ with
  | nil => simp [evalCnf]
  | cons C cs ih => simp [evalCnf, ih, Bool.and_assoc]

lemma evalClause_alo_iff (a vs : List Nat) :
    evalClause a (aloClause vs) = true ↔ 1 ≤ (vs.filter (evalVar a)).length := by
  induction vs with
  | nil => simp [aloClause, evalClause]
  | cons v t ih =>
    cases hv : evalVar a v
    · simp [aloClause, evalClause, evalLiteral, hv, ih]
    · simp [aloClause, evalClause, evalLiteral, hv]

lemma evalCnf_neg_pairs_true_iff (a : List Nat) (v : Nat) (vs : List Nat)
    (hv : evalVar a v = true) :
    evalCnf a (vs.map (fun w => [(false, v), (false, w)])) = true ↔
      (vs.filter (evalVar a)).length = 0 := by
  induction vs with
  | nil => simp [evalCnf]
  | cons w t ih =>
    cases hw : evalVar a w
    · simp [evalCnf, evalClause, evalLiteral, hv, hw, ih]
    · simp [evalCnf, evalClause, evalLiteral, hv, hw]

lemma evalCnf_neg_pairs_false (a : List Nat) (v : Nat) (vs : List Nat)
    (hv : evalVar a v = false) :
    evalCnf a (vs.map (fun w => [(false, v), (false, w)])) = true := by
  induction vs with
  | nil => simp [evalCnf]
  | cons w t ih =>
    simp [evalCnf, evalClause, evalLiteral, hv, ih]

/-! ### 3. 主定理 -/

theorem evalCnf_amoPairwise_iff (a vs : List Nat) :
    evalCnf a (amoPairwiseClauses vs) = true ↔ (vs.filter (evalVar a)).length ≤ 1 := by
  induction vs with
  | nil => simp [amoPairwiseClauses, evalCnf]
  | cons v t ih =>
    simp only [amoPairwiseClauses, evalCnf_append, Bool.and_eq_true]
    cases hv : evalVar a v
    · simp [evalCnf_neg_pairs_false a v t hv, List.filter, hv, ih]
    · simp only [evalCnf_neg_pairs_true_iff a v t hv, List.filter, hv, List.length_cons, ih]
      constructor
      · intro ⟨h0, _⟩; omega
      · intro hle; exact ⟨by omega, by omega⟩

theorem statement (a vs : List Nat) :
    evalCnf a (exactlyOnePairwise vs) = true ↔ (vs.filter (evalVar a)).length = 1 := by
  simp only [exactlyOnePairwise, evalCnf, Bool.and_eq_true,
    evalClause_alo_iff, evalCnf_amoPairwise_iff]
  omega

end PvsNP.Units.m3_exactly_one_pairwise

-- B族验收-20261129: 主定理公理门核查（终验附加行，原文未动）
#print axioms PvsNP.Units.m3_exactly_one_pairwise.evalCnf_amoPairwise_iff
#print axioms PvsNP.Units.m3_exactly_one_pairwise.statement
