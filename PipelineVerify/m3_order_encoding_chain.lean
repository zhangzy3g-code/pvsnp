/-
  Gemini 新补库模板（加赠）— B 族外延：m3_order_encoding_chain（权重 1）
  适用题 key：m3_order_encoding_chain（以及顺序编码 / sequential counter 单调链子句组）
  开发期精简 import：import PvsNP.Defs / import CookLevin
  终验与提交 import：import Mathlib / import PvsNP.Defs / import CookLevin

  说明：
  1. 100% 自有编写：直接对 `vs` 做列表归纳，证明相邻蕴含链 `[¬vs[i+1], vs[i]]` 等价于
     任意 `i ≤ j` 满足 `evalVar a vs[j] = true → evalVar a vs[i] = true`。
  2. 零重型依赖，可作为顺序计数器（sequential counter）与顺序编码的基础组件。
-/

import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

namespace PvsNP.Units.m3_order_encoding_chain

/-- 顺序编码单调链：`vs[k+1] → vs[k]`，即子句 `[(false, vs[k+1]), (true, vs[k])]` -/
def orderChainClauses : List Nat → List (List (Bool × Nat))
  | [] => []
  | [_] => []
  | v :: w :: rest => [(false, w), (true, v)] :: orderChainClauses (w :: rest)

theorem evalCnf_orderChain_iff (a : List Nat) :
    ∀ (vs : List Nat),
      evalCnf a (orderChainClauses vs) = true ↔
        ∀ i j (hi : i < vs.length) (hj : j < vs.length),
          i ≤ j → evalVar a vs[j] = true → evalVar a vs[i] = true
  | [] => by simp [orderChainClauses, evalCnf]
  | [_] => by
    simp only [orderChainClauses, evalCnf, List.length_singleton, true_iff]
    intro i j hi hj _ h
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact h
  | v :: w :: rest => by
    have ih := evalCnf_orderChain_iff a (w :: rest)
    simp only [orderChainClauses, evalCnf, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hhead, htail⟩ i j hi hj hij htj
      cases i with
      | zero =>
        cases j with
        | zero => exact htj
        | succ j' =>
          have hw : evalVar a w = true :=
            htail 0 j' (by simp) (by simpa using hj) (Nat.zero_le _) htj
          simp [evalClause, evalLiteral, hw] at hhead
          exact hhead
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact htail i' j' (by simpa using hi) (by simpa using hj) (Nat.le_of_succ_le_succ hij) htj
    · intro hall
      refine ⟨?_, ?_⟩
      · cases hw : evalVar a w
        · simp [evalClause, evalLiteral, hw]
        · have hv : evalVar a v = true :=
            hall 0 1 (by simp) (by simp) (by omega) hw
          simp [evalClause, evalLiteral, hv]
      · intro i j hi hj hij htj
        exact hall (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_le_succ hij) htj

end PvsNP.Units.m3_order_encoding_chain

-- B族验收-20261129: 主定理公理门核查（终验附加行，原文未动）
#print axioms PvsNP.Units.m3_order_encoding_chain.evalCnf_orderChain_iff
