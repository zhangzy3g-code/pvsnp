/-
  Gemini 自有重写模板 — B 族：二项式计数编码（at-least-k / at-most-k）
  替代原模板库他人版：tpl12_counting_atleastk.lean
  适用题 key：m3_at_least_k / m3_at_most_k / m3_counting_atleastk / *binomial*
  开发期精简 import：import PvsNP.Defs / import CookLevin / import Mathlib.Data.List.Sublists
  终验与提交 import：import Mathlib / import PvsNP.Defs / import CookLevin

  说明：
  1. 100% 自有重写：通过 `filter_length_add_not` 计数恒等式与 `sublist_filter_of_forall`
     抽屉桥直接证明双向等价，不依赖原他人版的 `exists_sub_iff` 结构。
  2. 同时覆盖 at-least-k（正文字子集长度 n - k + 1）与 at-most-k（负文字子集长度 k + 1）。
  3. 终验前按放题快照逐字对齐 `sublistsLen` 参数与最终定理头。
-/

import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

namespace PvsNP.Units.CountingBinomialTemplate

/-! ### 1. 列表计数与子列桥（纯标准库 / Mathlib.Data.List.Sublists） -/

lemma filter_length_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

lemma sublist_filter_of_forall {α : Type*} (p : α → Bool) :
    ∀ {s l : List α}, s.Sublist l → (∀ x ∈ s, p x = true) → s.Sublist (l.filter p)
  | _, _, List.Sublist.slnil, _ => List.Sublist.slnil
  | s, a :: l, List.Sublist.cons _ hsub, hall => by
    have ih := sublist_filter_of_forall p hsub hall
    by_cases hp : p a = true
    · simp only [List.filter, hp]
      exact List.Sublist.cons a ih
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter, hpf]
      exact ih
  | a :: s, a :: l, List.Sublist.cons₂ _ hsub, hall => by
    have ha : p a = true := hall a (List.mem_cons_self _ _)
    have hs : ∀ x ∈ s, p x = true := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [List.filter, ha]
    exact List.Sublist.cons₂ a (sublist_filter_of_forall p hsub hs)

/-! ### 2. 编码定义 -/

/-- at-least-k 二项式编码：任意 (n - k + 1) 个变量构成一个全正子句。 -/
def atLeastKClauses (vs : List Nat) (k : Nat) : List (List (Bool × Nat)) :=
  (vs.sublistsLen (vs.length - k + 1)).map (fun s => s.map (fun v => (true, v)))

/-- at-most-k 二项式编码：任意 (k + 1) 个变量构成一个全负子句。 -/
def atMostKClauses (vs : List Nat) (k : Nat) : List (List (Bool × Nat)) :=
  (vs.sublistsLen (k + 1)).map (fun s => s.map (fun v => (false, v)))

/-! ### 3. Adapter 引理（待 Muse 按 PvsNP.Defs / CookLevin 实库接口核对） -/

lemma evalClause_map_pos_iff (a : List Nat) (s : List Nat) :
    evalClause a (s.map (fun v => (true, v))) = true ↔ ∃ v ∈ s, evalVar a v = true := by
  induction s with
  | nil => simp [evalClause]
  | cons v t ih =>
    simp [evalClause, evalLiteral, ih]

lemma evalClause_map_neg_iff (a : List Nat) (s : List Nat) :
    evalClause a (s.map (fun v => (false, v))) = true ↔ ∃ v ∈ s, evalVar a v = false := by
  induction s with
  | nil => simp [evalClause]
  | cons v t ih =>
    simp [evalClause, evalLiteral, ih]

lemma evalCnf_eq_true_iff (a : List Nat) (N : List (List (Bool × Nat))) :
    evalCnf a N = true ↔ ∀ C ∈ N, evalClause a C = true := by
  induction N with
  | nil => simp [evalCnf]
  | cons C cs ih => simp [evalCnf, ih]

/-! ### 4. 主定理：at-least-k 与 at-most-k 刻画 -/

theorem evalCnf_atLeastK_iff (a vs : List Nat) (k : Nat) (hk : k ≤ vs.length) :
    evalCnf a (atLeastKClauses vs k) = true ↔ k ≤ (vs.filter (evalVar a)).length := by
  have hsum := filter_length_add_not (evalVar a) vs
  constructor
  · intro hsat
    by_contra hlt
    push_neg at hlt
    set m := vs.length - k + 1
    set fs := vs.filter (fun v => !evalVar a v)
    have hfs_ge : m ≤ fs.length := by omega
    set s := fs.take m
    have hs_sub : s.Sublist vs := (List.take_sublist m fs).trans (List.filter_sublist)
    have hs_len : s.length = m := List.length_take_of_le hfs_ge
    have hs_mem : s ∈ vs.sublistsLen m := List.mem_sublistsLen.mpr ⟨hs_sub, hs_len⟩
    have hC_mem : s.map (fun v => (true, v)) ∈ atLeastKClauses vs k :=
      List.mem_map.mpr ⟨s, hs_mem, rfl⟩
    have hC_true := (evalCnf_eq_true_iff a _).mp hsat _ hC_mem
    rcases (evalClause_map_pos_iff a s).mp hC_true with ⟨v, hv_s, hv_true⟩
    have hv_fs : v ∈ fs := List.mem_of_mem_take hv_s
    have hv_false : (!evalVar a v) = true := (List.mem_filter.mp hv_fs).2
    simp [hv_true] at hv_false
  · intro hge
    rw [evalCnf_eq_true_iff]
    intro C hC
    rcases List.mem_map.mp hC with ⟨s, hs_mem, rfl⟩
    rcases List.mem_sublistsLen.mp hs_mem with ⟨hs_sub, hs_len⟩
    rw [evalClause_map_pos_iff]
    by_contra hnone
    push_neg at hnone
    have hall_false : ∀ v ∈ s, (!evalVar a v) = true := by
      intro v hv
      have hne := hnone v hv
      cases hv' : evalVar a v
      · rfl
      · exact absurd hv' hne
    have hsub_fs : s.Sublist (vs.filter (fun v => !evalVar a v)) :=
      sublist_filter_of_forall (fun v => !evalVar a v) hs_sub hall_false
    have hle := hsub_fs.length_le
    omega

theorem evalCnf_atMostK_iff (a vs : List Nat) (k : Nat) :
    evalCnf a (atMostKClauses vs k) = true ↔ (vs.filter (evalVar a)).length ≤ k := by
  constructor
  · intro hsat
    by_contra hgt
    push_neg at hgt
    set ts := vs.filter (evalVar a)
    have hts_ge : k + 1 ≤ ts.length := hgt
    set s := ts.take (k + 1)
    have hs_sub : s.Sublist vs := (List.take_sublist (k + 1) ts).trans List.filter_sublist
    have hs_len : s.length = k + 1 := List.length_take_of_le hts_ge
    have hs_mem : s ∈ vs.sublistsLen (k + 1) := List.mem_sublistsLen.mpr ⟨hs_sub, hs_len⟩
    have hC_mem : s.map (fun v => (false, v)) ∈ atMostKClauses vs k :=
      List.mem_map.mpr ⟨s, hs_mem, rfl⟩
    have hC_true := (evalCnf_eq_true_iff a _).mp hsat _ hC_mem
    rcases (evalClause_map_neg_iff a s).mp hC_true with ⟨v, hv_s, hv_false⟩
    have hv_ts : v ∈ ts := List.mem_of_mem_take hv_s
    have hv_true : evalVar a v = true := (List.mem_filter.mp hv_ts).2
    simp [hv_true] at hv_false
  · intro hle
    rw [evalCnf_eq_true_iff]
    intro C hC
    rcases List.mem_map.mp hC with ⟨s, hs_mem, rfl⟩
    rcases List.mem_sublistsLen.mp hs_mem with ⟨hs_sub, hs_len⟩
    rw [evalClause_map_neg_iff]
    by_contra hnone
    push_neg at hnone
    have hall_true : ∀ v ∈ s, evalVar a v = true := by
      intro v hv
      have hne := hnone v hv
      cases hv' : evalVar a v
      · exact absurd hv' hne
      · rfl
    have hsub_ts : s.Sublist (vs.filter (evalVar a)) :=
      sublist_filter_of_forall (evalVar a) hs_sub hall_true
    have hlen_le := hsub_ts.length_le
    omega

end PvsNP.Units.CountingBinomialTemplate

-- B族验收-20261129: 主定理公理门核查（终验附加行，原文未动）
#print axioms PvsNP.Units.CountingBinomialTemplate.evalCnf_atLeastK_iff
#print axioms PvsNP.Units.CountingBinomialTemplate.evalCnf_atMostK_iff
