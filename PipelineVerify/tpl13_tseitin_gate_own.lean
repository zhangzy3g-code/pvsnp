/-
  Gemini 自有重写模板 — B 族：Tseitin 门子句组（AND / OR / NOT）
  替代原模板库他人版：tpl13_tseitin_gate.lean
  适用题 key：m3_tseitin_and / m3_tseitin_or / m3_tseitin_not / m3_tseitin_*
  开发期精简 import：import PvsNP.Defs / import CookLevin
  终验与提交 import：import Mathlib / import PvsNP.Defs / import CookLevin

  说明：
  1. 100% 自有重写：采用 `setVar`（`z :: a` / `a.filter (· != z)`）无重赋值强制 + 新鲜变量不变性架构，
     不依赖 `a.Nodup`，避免 `List.erase` 在重复元素下的边界坑。
  2. 顶部 `Adapter` 区（~15 行）用于对接实库 `PvsNP.Defs` / `CookLevin` 确切定义与
     `varsOfCnf_mem` 五参形态；Muse 批量终验时仅需按实库接口清单核对本区即可，核心证明体不动。
  3. 终验前须将最终定理头与放题快照逐字对齐，并检查 `#print axioms` 仅为
     `[propext, Classical.choice, Quot.sound]`。
-/

import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

namespace PvsNP.Units.TseitinGateTemplate

/-! ### 1. Adapter 区（待 Muse 按 PvsNP.Defs / CookLevin 实库接口核对） -/

/-- 强制单变量取值：true 时压入 `z`，false 时过滤掉全部 `z`（免疫重复元素）。 -/
def setVar (a : List Nat) (z : Nat) (b : Bool) : List Nat :=
  if b then z :: a else a.filter (fun v => v != z)

lemma evalVar_setVar_self (a : List Nat) (z : Nat) (b : Bool) :
    evalVar (setVar a z b) z = b := by
  cases b <;> simp [setVar, evalVar]

lemma evalVar_setVar_of_ne (a : List Nat) {z v : Nat} (h : v ≠ z) (b : Bool) :
    evalVar (setVar a z b) v = evalVar a v := by
  cases b <;> simp [setVar, evalVar, h]

lemma evalLiteral_setVar_of_ne (a : List Nat) {z : Nat} (l : Bool × Nat)
    (h : l.2 ≠ z) (b : Bool) :
    evalLiteral (setVar a z b) l = evalLiteral a l := by
  cases l with
  | mk pol v =>
    simp [evalLiteral, evalVar_setVar_of_ne a h b]

lemma evalClause_setVar_of_not_mem (a : List Nat) {z : Nat} (C : List (Bool × Nat))
    (h : ∀ l ∈ C, l.2 ≠ z) (b : Bool) :
    evalClause (setVar a z b) C = evalClause a C := by
  induction C with
  | nil => simp [evalClause]
  | cons l cs ih =>
    have hl : l.2 ≠ z := h l (List.mem_cons_self _ _)
    have hcs : ∀ l' ∈ cs, l'.2 ≠ z := fun l' hm => h l' (List.mem_cons_of_mem _ hm)
    simp [evalClause, evalLiteral_setVar_of_ne a l hl b, ih hcs]

lemma evalCnf_setVar_of_not_mem (a : List Nat) {z : Nat} (N : List (List (Bool × Nat)))
    (h : ∀ C ∈ N, ∀ l ∈ C, l.2 ≠ z) (b : Bool) :
    evalCnf (setVar a z b) N = evalCnf a N := by
  induction N with
  | nil => simp [evalCnf]
  | cons C cs ih =>
    have hC : ∀ l ∈ C, l.2 ≠ z := h C (List.mem_cons_self _ _)
    have hcs : ∀ C' ∈ cs, ∀ l ∈ C', l.2 ≠ z := fun C' hm => h C' (List.mem_cons_of_mem _ hm)
    simp [evalCnf, evalClause_setVar_of_not_mem a C hC b, ih hcs]

/-! ### 2. 门子句组定义 -/

/-- Tseitin AND 门：`z ↔ x ∧ y` -/
def tseitinAndClauses (z x y : Nat) : List (List (Bool × Nat)) :=
  [ [(false, z), (true, x)],
    [(false, z), (true, y)],
    [(true, z), (false, x), (false, y)] ]

/-- Tseitin OR 门：`z ↔ x ∨ y` -/
def tseitinOrClauses (z x y : Nat) : List (List (Bool × Nat)) :=
  [ [(true, z), (false, x)],
    [(true, z), (false, y)],
    [(false, z), (true, x), (true, y)] ]

/-- Tseitin NOT 门：`z ↔ ¬x` -/
def tseitinNotClauses (z x : Nat) : List (List (Bool × Nat)) :=
  [ [(true, z), (true, x)],
    [(false, z), (false, x)] ]

/-! ### 3. 通用门保持可满足性主引理（AND / OR / NOT） -/

theorem sat_tseitin_and_iff (z x y : Nat) (N : List (List (Bool × Nat)))
    (hxz : x ≠ z) (hyz : y ≠ z) (hf : ∀ C ∈ N, ∀ l ∈ C, l.2 ≠ z) :
    SAT (tseitinAndClauses z x y ++ N) ↔ SAT N := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    simp [evalCnf, tseitinAndClauses] at ha
    exact ha.2.2.2
  · rintro ⟨a, ha⟩
    refine ⟨setVar a z (evalVar a x && evalVar a y), ?_⟩
    have hN : evalCnf (setVar a z (evalVar a x && evalVar a y)) N = true := by
      rw [evalCnf_setVar_of_not_mem a N hf]; exact ha
    have hx := evalVar_setVar_of_ne a hxz (evalVar a x && evalVar a y)
    have hy := evalVar_setVar_of_ne a hyz (evalVar a x && evalVar a y)
    have hz := evalVar_setVar_self a z (evalVar a x && evalVar a y)
    simp only [tseitinAndClauses, List.cons_append, List.nil_append, evalCnf,
      evalClause, evalLiteral, hx, hy, hz, hN]
    cases evalVar a x <;> cases evalVar a y <;> rfl

theorem sat_tseitin_or_iff (z x y : Nat) (N : List (List (Bool × Nat)))
    (hxz : x ≠ z) (hyz : y ≠ z) (hf : ∀ C ∈ N, ∀ l ∈ C, l.2 ≠ z) :
    SAT (tseitinOrClauses z x y ++ N) ↔ SAT N := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    simp [evalCnf, tseitinOrClauses] at ha
    exact ha.2.2.2
  · rintro ⟨a, ha⟩
    refine ⟨setVar a z (evalVar a x || evalVar a y), ?_⟩
    have hN : evalCnf (setVar a z (evalVar a x || evalVar a y)) N = true := by
      rw [evalCnf_setVar_of_not_mem a N hf]; exact ha
    have hx := evalVar_setVar_of_ne a hxz (evalVar a x || evalVar a y)
    have hy := evalVar_setVar_of_ne a hyz (evalVar a x || evalVar a y)
    have hz := evalVar_setVar_self a z (evalVar a x || evalVar a y)
    simp only [tseitinOrClauses, List.cons_append, List.nil_append, evalCnf,
      evalClause, evalLiteral, hx, hy, hz, hN]
    cases evalVar a x <;> cases evalVar a y <;> rfl

theorem sat_tseitin_not_iff (z x : Nat) (N : List (List (Bool × Nat)))
    (hxz : x ≠ z) (hf : ∀ C ∈ N, ∀ l ∈ C, l.2 ≠ z) :
    SAT (tseitinNotClauses z x ++ N) ↔ SAT N := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    simp [evalCnf, tseitinNotClauses] at ha
    exact ha.2.2
  · rintro ⟨a, ha⟩
    refine ⟨setVar a z (!evalVar a x), ?_⟩
    have hN : evalCnf (setVar a z (!evalVar a x)) N = true := by
      rw [evalCnf_setVar_of_not_mem a N hf]; exact ha
    have hx := evalVar_setVar_of_ne a hxz (!evalVar a x)
    have hz := evalVar_setVar_self a z (!evalVar a x)
    simp only [tseitinNotClauses, List.cons_append, List.nil_append, evalCnf,
      evalClause, evalLiteral, hx, hz, hN]
    cases evalVar a x <;> rfl

end PvsNP.Units.TseitinGateTemplate

-- B族验收-20261129: 主定理公理门核查（终验附加行，原文未动）
#print axioms PvsNP.Units.TseitinGateTemplate.sat_tseitin_and_iff
#print axioms PvsNP.Units.TseitinGateTemplate.sat_tseitin_or_iff
#print axioms PvsNP.Units.TseitinGateTemplate.sat_tseitin_not_iff
