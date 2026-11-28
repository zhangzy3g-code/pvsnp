/-
  Gemini 新补库模板 — B 族外延：m3_amo_binary（权重 2）
  适用题 key：m3_amo_binary
  开发期精简 import：import PvsNP.Defs / import CookLevin / import Mathlib.Data.Nat.Bitwise
  终验与提交 import：import Mathlib / import PvsNP.Defs / import CookLevin

  说明：
  1. 100% 自有编写：二进制辅助变量编码 AMO（n ≤ 2^m，辅助变量列表 bs 长 m 且与 vs/N 互不相交）。
  2. 正向：若两个不同下标 i ≠ j 均取 true，利用 `exists_testBit_ne_of_ne_lt_two_pow` 找到
     第 r 位比特不同，推出 `evalVar a bs[r]` 既真又假矛盾。
  3. 反向：若至多 1 个 `v ∈ vs` 为 true，通过 `setBitVars` 将辅助变量 `bs` 赋成该唯一真下标的
     二进制展开（若全假则任取 0），不动 `vs` 与 `N` 上任何变量。
  4. 终验前按放题快照逐字核对二进制编码子句顺序与新鲜性假设形态。
-/

import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

namespace PvsNP.Units.m3_amo_binary

/-! ### 1. 比特区分引理 -/

lemma exists_testBit_ne_of_ne_lt_two_pow :
    ∀ {m i j : Nat}, i < 2 ^ m → j < 2 ^ m → i ≠ j →
      ∃ r < m, Nat.testBit i r ≠ Nat.testBit j r
  | 0, i, j, hi, hj, hne => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    exact absurd (by omega) hne
  | m + 1, i, j, hi, hj, hne => by
    by_cases h0 : Nat.testBit i 0 ≠ Nat.testBit j 0
    · exact ⟨0, Nat.zero_lt_succ m, h0⟩
    · push_neg at h0
      have hmod : i % 2 = j % 2 := by
        have hti : Nat.testBit i 0 = decide (i % 2 = 1) := by simp [Nat.testBit_zero]
        have htj : Nat.testBit j 0 = decide (j % 2 = 1) := by simp [Nat.testBit_zero]
        rw [hti, htj] at h0
        omega
      have hdiv_ne : i / 2 ≠ j / 2 := by omega
      have hi' : i / 2 < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        omega
      have hj' : j / 2 < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        omega
      rcases exists_testBit_ne_of_ne_lt_two_pow hi' hj' hdiv_ne with ⟨r, hr, hbit⟩
      refine ⟨r + 1, Nat.succ_lt_succ hr, ?_⟩
      simpa [Nat.testBit_succ] using hbit

/-! ### 2. 编码定义与批量辅助位赋值 -/

/-- 单个下标 i 对应的 m 条二进制约束子句：¬vs[i] ∨ (bit(i,r) ? bs[r] : ¬bs[r]) -/
def amoBinaryRow (v : Nat) (i : Nat) (bs : List Nat) : List (List (Bool × Nat)) :=
  (bs.zipIdx).map (fun (b, r) => [(false, v), (Nat.testBit i r, b)])

/-- 完整二进制 AMO 编码子句组 -/
def amoBinaryClauses (vs bs : List Nat) : List (List (Bool × Nat)) :=
  (vs.zipIdx).flatMap (fun (v, i) => amoBinaryRow v i bs)

/-- 仅在辅助位 `bs` 上写入整数 `idx` 的二进制展开，其余变量保持 `a` 不变 -/
def setBitVars (a : List Nat) (bs : List Nat) (idx : Nat) : List Nat :=
  let cleaned := a.filter (fun v => !bs.contains v)
  let onBits := (bs.zipIdx).filterMap (fun (b, r) => if Nat.testBit idx r then some b else none)
  onBits ++ cleaned

/-! ### 3. Adapter 引理（待 Muse 按 PvsNP.Defs / CookLevin 实库接口核对） -/

lemma evalVar_setBitVars_of_not_mem (a bs : List Nat) (idx v : Nat) (hv : v ∉ bs) :
    evalVar (setBitVars a bs idx) v = evalVar a v := by
  have h1 : v ∉ (bs.zipIdx).filterMap (fun (b, r) => if Nat.testBit idx r then some b else none) := by
    intro hm
    rcases List.mem_filterMap.mp hm with ⟨⟨b, r⟩, hmem, hsome⟩
    split at hsome
    · cases hsome
      have hb : b ∈ bs := (List.mem_zipIdx.mp hmem).1
      exact hv hb
    · cases hsome
  simp [setBitVars, evalVar, h1, hv]

lemma evalVar_setBitVars_at (a bs : List Nat) (hnd : bs.Nodup) (idx : Nat)
    (r : Nat) (hr : r < bs.length) :
    evalVar (setBitVars a bs idx) bs[r] = Nat.testBit idx r := by
  have hmem_bs : bs[r] ∈ bs := List.getElem_mem hr
  have hclean : bs[r] ∉ a.filter (fun v => !bs.contains v) := by
    simp [hmem_bs]
  cases hbit : Nat.testBit idx r
  · -- 期望为 false：需证 bs[r] ∉ onBits
    have hnot : bs[r] ∉ (bs.zipIdx).filterMap
        (fun (b, k) => if Nat.testBit idx k then some b else none) := by
      intro hm
      rcases List.mem_filterMap.mp hm with ⟨⟨b, k⟩, hzk, hsome⟩
      split at hsome
      · rename_i htk
        cases hsome
        rcases List.mem_zipIdx.mp hzk with ⟨hk_lt, hbk⟩
        have hkr : k = r := (List.Nodup.getElem_inj_iff hnd).mp (by simpa using hbk)
        subst hkr
        simp [hbit] at htk
      · cases hsome
    simp [setBitVars, evalVar, hnot, hclean]
  · -- 期望为 true：证 bs[r] ∈ onBits
    have hin : bs[r] ∈ (bs.zipIdx).filterMap
        (fun (b, k) => if Nat.testBit idx k then some b else none) := by
      refine List.mem_filterMap.mpr ⟨(bs[r], r), ?_, ?_⟩
      · exact List.mem_zipIdx.mpr ⟨hr, rfl⟩
      · simp [hbit]
    simp [setBitVars, evalVar, hin]

lemma evalCnf_eq_true_iff (a : List Nat) (N : List (List (Bool × Nat))) :
    evalCnf a N = true ↔ ∀ C ∈ N, evalClause a C = true := by
  induction N with
  | nil => simp [evalCnf]
  | cons C cs ih => simp [evalCnf, ih]

/-! ### 4. 正向（Soundness）与反向（Completeness）主定理 -/

/-- 正向：满足二进制 AMO 编码 ⇒ 至多一个下标为真 -/
theorem amo_binary_sound (a vs bs : List Nat)
    (hlen : vs.length ≤ 2 ^ bs.length)
    (hsat : evalCnf a (amoBinaryClauses vs bs) = true) :
    ∀ i j (hi : i < vs.length) (hj : j < vs.length),
      evalVar a vs[i] = true → evalVar a vs[j] = true → i = j := by
  intro i j hi hj hti htj
  by_contra hne
  have hi2 : i < 2 ^ bs.length := lt_of_lt_of_le hi hlen
  have hj2 : j < 2 ^ bs.length := lt_of_lt_of_le hj hlen
  rcases exists_testBit_ne_of_ne_lt_two_pow hi2 hj2 hne with ⟨r, hr, hbit⟩
  have hci : [(false, vs[i]), (Nat.testBit i r, bs[r])] ∈ amoBinaryClauses vs bs := by
    refine List.mem_flatMap.mpr ⟨(vs[i], i), List.mem_zipIdx.mpr ⟨hi, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨(bs[r], r), List.mem_zipIdx.mpr ⟨hr, rfl⟩, rfl⟩
  have hcj : [(false, vs[j]), (Nat.testBit j r, bs[r])] ∈ amoBinaryClauses vs bs := by
    refine List.mem_flatMap.mpr ⟨(vs[j], j), List.mem_zipIdx.mpr ⟨hj, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨(bs[r], r), List.mem_zipIdx.mpr ⟨hr, rfl⟩, rfl⟩
  have hti' := (evalCnf_eq_true_iff a _).mp hsat _ hci
  have htj' := (evalCnf_eq_true_iff a _).mp hsat _ hcj
  simp [evalClause, evalLiteral, hti] at hti'
  simp [evalClause, evalLiteral, htj] at htj'
  -- hti' : evalVar a bs[r] = Nat.testBit i r；htj' : evalVar a bs[r] = Nat.testBit j r
  exact hbit (hti'.symm.trans htj')

/-- 反向：至多一个下标为真 ⇒ 存在仅改写新鲜辅助位 `bs` 的扩展赋值满足编码 -/
theorem amo_binary_complete (a vs bs : List Nat)
    (hnd_bs : bs.Nodup)
    (hdisj : ∀ v ∈ vs, v ∉ bs)
    (hamo : ∀ i j (hi : i < vs.length) (hj : j < vs.length),
      evalVar a vs[i] = true → evalVar a vs[j] = true → i = j) :
    ∃ a', (∀ v, v ∉ bs → evalVar a' v = evalVar a v) ∧
          evalCnf a' (amoBinaryClauses vs bs) = true := by
  by_cases hex : ∃ i, ∃ hi : i < vs.length, evalVar a vs[i] = true
  · rcases hex with ⟨i₀, hi₀, hti₀⟩
    refine ⟨setBitVars a bs i₀, fun v hv => evalVar_setBitVars_of_not_mem a bs i₀ v hv, ?_⟩
    rw [evalCnf_eq_true_iff]
    intro C hC
    rcases List.mem_flatMap.mp hC with ⟨⟨v, i⟩, hvi, hCrow⟩
    rcases List.mem_zipIdx.mp hvi with ⟨hi, rfl⟩
    rcases List.mem_map.mp hCrow with ⟨⟨b, r⟩, hbr, rfl⟩
    rcases List.mem_zipIdx.mp hbr with ⟨hr, rfl⟩
    have hv_eq : evalVar (setBitVars a bs i₀) vs[i] = evalVar a vs[i] :=
      evalVar_setBitVars_of_not_mem a bs i₀ vs[i] (hdisj vs[i] (List.getElem_mem hi))
    cases hvi_val : evalVar a vs[i]
    · simp [evalClause, evalLiteral, hv_eq, hvi_val]
    · have hi_eq : i = i₀ := hamo i i₀ hi hi₀ hvi_val hti₀
      subst hi_eq
      have hb_val := evalVar_setBitVars_at a bs hnd_bs i r hr
      simp [evalClause, evalLiteral, hb_val]
  · push_neg at hex
    refine ⟨a, fun _ _ => rfl, ?_⟩
    rw [evalCnf_eq_true_iff]
    intro C hC
    rcases List.mem_flatMap.mp hC with ⟨⟨v, i⟩, hvi, hCrow⟩
    rcases List.mem_zipIdx.mp hvi with ⟨hi, rfl⟩
    rcases List.mem_map.mp hCrow with ⟨⟨b, r⟩, _, rfl⟩
    have hfalse : evalVar a vs[i] = false := Bool.eq_false_iff.mpr (hex i hi)
    simp [evalClause, evalLiteral, hfalse]

end PvsNP.Units.m3_amo_binary

-- B族验收-20261129: 主定理公理门核查（终验附加行，原文未动）
#print axioms PvsNP.Units.m3_amo_binary.amo_binary_sound
#print axioms PvsNP.Units.m3_amo_binary.amo_binary_complete
