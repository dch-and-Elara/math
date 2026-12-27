import Network.Assouad
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Network.Gaps
open Set

/-- Cover a line segment by a grid of closed intervals. -/
lemma grid (m : ℕ) (hm : 0 < m) (a r z : ℝ)
    (hz : a ≤ z) (hu : z ≤ a + 2 * m * r) :
    ∃ i ∈ Finset.range m, dist z (a + (2*(i:ℝ)+1)*r) ≤ r := by
  induction m with
  | zero => omega
  | succ m ih =>
    push_cast at hu
    by_cases l : a + 2*m*r ≤ z
    · exact ⟨m,Finset.mem_range.mpr (by omega),by
        rw [Real.dist_eq,abs_le]; constructor <;> linarith⟩
    have hp : 0 < m := Nat.pos_of_ne_zero (fun h => by subst m; norm_num at l; linarith)
    obtain ⟨i,hi,he⟩ := ih hp (le_of_not_ge l)
    exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)),he⟩

def Missing (K : Set ℝ) (ε : ℝ) : Prop :=
  ∀ a R : ℝ, 0 < R → ∃ y ∈ Icc (-1:ℝ) 1, ∀ z ∈ K, R * ε < dist (a + R*y) z

theorem drop_one {K : Set ℝ} {ε : ℝ} (hole : Missing K ε)
    (m : ℕ) (hm : 1 < m) (hε : 2 ≤ m * ε) (a R : ℝ) (hR : 0 < R) :
    ∃ c : ℕ → ℝ, ∃ s : Finset ℕ, s.card = m-1 ∧
    ∀ z ∈ K, dist z a ≤ R → ∃ i ∈ s, dist z (c i) ≤ R / m := by
  have hm' : (0 : ℝ) < m := by positivity
  let r : ℝ := R / m
  let c (i : ℕ) : ℝ := a-R+(2*(i:ℝ)+1)*r
  have hr : 0 < r := div_pos hR hm'
  have eq : (m:ℝ) * r = R := mul_div_cancel₀ _ hm'.ne'
  have near (z : ℝ) (hz : dist z a ≤ R) : ∃ i ∈ Finset.range m, dist z (c i) ≤ r := by
    rw [Real.dist_eq,abs_le] at hz
    exact grid m (by omega) (a-R) r z (by linarith) (by linarith)
  obtain ⟨y,hy,hg⟩ := hole a R hR
  obtain ⟨j,hj,hyj⟩ := near (a+R*y) (by
    rw [Real.dist_eq,abs_le]
    constructor <;> nlinarith [hy.1,hy.2])
  refine ⟨c,(Finset.range m).erase j,by rw [Finset.card_erase_of_mem hj,Finset.card_range],?_⟩
  intro z hz hz'
  obtain ⟨i,hi,h⟩ := near z hz'
  refine ⟨i,Finset.mem_erase.mpr ⟨?_,hi⟩,h⟩
  rintro rfl
  have lo := hg z hz
  have hi' := dist_triangle (a+R*y) (c i) z
  rw [dist_comm (c i) z] at hi'
  have ub : 2 * r ≤ R * ε := by
    calc
      _ ≤ ((m:ℝ)*ε)*r := mul_le_mul_of_nonneg_right hε hr.le
      _ = _ := by rw [mul_right_comm,eq]
  linarith

theorem iter_cover {K : Set ℝ} {ε : ℝ} (hole : Missing K ε)
    (m : ℕ) (hm : 1 < m) (hε : 2 ≤ m * ε) (n : ℕ) (a R : ℝ) (hR : 0 < R) :
    ∃ C : Finset ℝ, C.card ≤ (m-1)^n ∧
    ∀ z ∈ K, dist z a ≤ R → ∃ w ∈ C, dist z w ≤ R / (m:ℝ)^n := by
  classical
  induction n generalizing a R with
  | zero => exact ⟨{a},by simp,fun z _ h => ⟨a,by simp,by simpa using h⟩⟩
  | succ n ih =>
    obtain ⟨c,s,hs,hc⟩ := drop_one hole m hm hε a R hR
    choose C size cover using fun i => ih (c i) (R/m) (by positivity)
    refine ⟨s.biUnion C,?_,?_⟩
    · calc
        _ ≤ ∑ i ∈ s, (C i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ s, (m-1)^n := Finset.sum_le_sum (fun i _ => size i)
        _ = _ := by rw [Finset.sum_const,hs,smul_eq_mul,pow_succ']
    · intro z hz h
      obtain ⟨i,hi,hi'⟩ := hc z hz h
      obtain ⟨w,hw,hw'⟩ := cover i z hz hi'
      refine ⟨w,Finset.mem_biUnion.mpr ⟨i,hi,hw⟩,?_⟩
      rw [pow_succ', div_mul_eq_div_div]
      exact hw'

end Network.Gaps
