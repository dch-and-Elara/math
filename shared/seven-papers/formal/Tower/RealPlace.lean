import Tower.Seed
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace Seven.Tower.Seed
noncomputable section
def realF (x : ℝ) : ℝ := 149361408*x^8 + 11711831040*x^7 - 295798809600*x^6 +
  2920565088000*x^5 + 2359532100000*x^4 - 16515100200000*x^3 -
  9458561000000*x^2 - 2117716250000*x + 152719921875


def realNum (x : ℝ) : ℝ :=
  (-107014797961808339002522708330115336429097463630758924575616)*x^7 +
  (-8358611952344264192037379768114386471263666778834361247757120)*x^6 +
  (214493300256472820373144716102404190465913054105766890575546400)*x^5 +
  (-2157782708891591258109678131876767441200620788375707560133810000)*x^4 +
  (-1039962411814133071320554485958550806000807344994303626603725000)*x^3 +
  (12249522661625523561389314060078798823313284370862530765576712500)*x^2 +
  (2916303854100843019632817978590155735721929513655381897612218750)*x^1 +
  (-205593836625778861257790681805353386439521333325873090158046875)*x^0


lemma cast_realF (z : ℤ) : realF (z : ℝ) = ↑(octic z) := by
  unfold realF octic
  push_cast
  rfl
lemma cast_realNum (z : ℤ) : realNum (z : ℝ) = ↑(numC z) := by
  unfold realNum numC
  push_cast
  rfl

set_option maxHeartbeats 1200000 in
lemma interval_negative {x : ℝ} (ha : 5647/100000 ≤ x) (hb : x ≤ 5648/100000) :
    realNum x / denC < -7/10000 := by
  apply (div_lt_iff₀ (by norm_num [denC] : (0:ℝ) < denC)).mpr
  have bounds (i : ℕ) : (5647/100000:ℝ)^i ≤ x^i ∧ x^i ≤ (5648/100000:ℝ)^i :=
    ⟨pow_le_pow_left₀ (by norm_num) ha _,pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 5647/100000).trans ha) hb _⟩
  have h1 := bounds (1 : ℕ)
  have h2 := bounds (2 : ℕ)
  have h3 := bounds (3 : ℕ)
  have h4 := bounds (4 : ℕ)
  have h5 := bounds (5 : ℕ)
  have h6 := bounds (6 : ℕ)
  have h7 := bounds (7 : ℕ)
  norm_num [realNum,denC] at *
  linarith

set_option maxHeartbeats 1000000 in
theorem real_place :
    ∃ x : ℝ, x ∈ Set.Icc (5647/100000) (5648/100000) ∧ realF x = 0 ∧
      realNum x / denC < -7/10000 := by
  have cont : Continuous realF := by unfold realF; fun_prop
  have e := intermediate_value_Icc' (f:=realF)
    (by norm_num : (5647/100000:ℝ) ≤ 5648/100000) cont.continuousOn
  obtain ⟨x,hx,hr⟩ := e (show (0:ℝ) ∈ Set.Icc (realF (5648/100000)) (realF (5647/100000)) from
    ⟨by norm_num [realF],by norm_num [realF]⟩)
  exact ⟨x,hx,hr,interval_negative hx.1 hx.2⟩

#print axioms real_place
end
end Seven.Tower.Seed
