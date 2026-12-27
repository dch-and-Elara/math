import Network.SourceVectorTangent

namespace Network.VectorSource
open Set
variable {m t : ℕ} {K : Set (Block m)}

noncomputable def cubePoint (c R : ℝ) (i : Fin t) : ℝ := c - R + (2*i.val + 1) * (R/t)

theorem tile_line {c R x : ℝ} (ht : 1 < t) (hr : 0 < R) (hx : dist x c ≤ R) :
    ∃ i : Fin t, dist x (cubePoint c R i) ≤ R/t := by
  have ht' : (0:ℝ) < t := by positivity
  have hb : 0 < R/t := by positivity
  have he := mul_div_cancel₀ R ht'.ne'
  rw [Real.dist_eq,abs_le] at hx
  let z := (x - (c-R))/(2*(R/t))
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  let k := ⌊z⌋₊
  let i : Fin t := ⟨min k (t-1),by omega⟩
  refine ⟨i,?_⟩
  have hl : (i.val:ℝ) ≤ z := (Nat.cast_le.mpr (min_le_left k (t-1))).trans (Nat.floor_le hz)
  have hu : z ≤ (i.val:ℝ) + 1 := by
    rcases le_total k (t-1) with h|h
    · simp only [i,min_eq_left h]
      exact (Nat.lt_floor_add_one z).le
    · have h' : i.val+1 = t := by dsimp [i]; omega
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,h']
      exact (div_le_iff₀ (by positivity : 0 < 2*(R/t))).mpr (by linarith)
  rw [Real.dist_eq,cubePoint,abs_le]
  constructor <;> linarith [(le_div_iff₀ (by positivity : 0 < 2*(R/t))).mp hl,
    (div_le_iff₀ (by positivity : 0 < 2*(R/t))).mp hu]

noncomputable def cube (c : Block m) (R : ℝ) (a : Fin m → Fin t) : Block m :=
  fun i => cubePoint (c i) R (a i)

theorem tile {c x : Block m} {R : ℝ} (ht : 1 < t) (hr : 0 < R) (hx : dist x c ≤ R) :
    ∃ a : Fin m → Fin t, dist x (cube c R a) ≤ R/t := by
  choose a ha using fun i => tile_line ht hr ((dist_le_pi_dist x c i).trans hx)
  exact ⟨a,(dist_pi_le_iff (by positivity : (0:ℝ) ≤ R/t)).mpr ha⟩

theorem hole_of_no_patches (h : ¬FinePatches K) :
    ∃ t : ℕ, 1 < t ∧ ∀ c : Block m, ∀ R : ℝ, 0 < R →
      ∃ a : Fin m → Fin t, ∀ z ∈ K, R/t < dist z (cube c R a) := by
  unfold FinePatches at h
  push Not at h
  obtain ⟨ε,hε,h⟩ := h
  obtain ⟨t,ht⟩ := exists_nat_gt (max 4 (4/ε))
  have ht₄ := (le_max_left _ _).trans_lt ht
  have ht' : 1 < t := by exact_mod_cast (show (1:ℝ) < t by linarith)
  have hte := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt ht)
  refine ⟨t,ht',fun c R hR => ?_⟩
  have ht₀ : (0:ℝ) < t := by positivity
  have hw : 2*(R/t) ≤ R/2 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ ht₀).mpr (by nlinarith)
  have he : 2*(R/t) ≤ R/2*ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ht₀).mpr
    linarith [mul_lt_mul_of_pos_left hte hR]
  suffices ∃ y, dist y c ≤ R ∧ ∀ z ∈ K, 2*(R/t) < dist y z by
    obtain ⟨y,hy,hole⟩ := this
    obtain ⟨a,ha⟩ := tile ht' hR hy
    refine ⟨a,fun z hz => ?_⟩
    have hd := dist_triangle y (cube c R a) z
    rw [dist_comm z]
    linarith [hole z hz]
  by_cases hh : ∃ x ∈ K, dist x c ≤ R/2
  · obtain ⟨x,hx,hxc⟩ := hh
    obtain ⟨y,hy,hole⟩ := h x hx (R/2) (by positivity)
    refine ⟨x + (R/2) • y,?_,fun z hz => he.trans_lt (hole z hz)⟩
    apply (dist_triangle _ x _).trans
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < R/2)]
    nlinarith
  · refine ⟨c,by simpa using hR.le,fun z hz => ?_⟩
    rw [dist_comm]
    exact hw.trans_lt (lt_of_not_ge fun h => hh ⟨z,hz,h⟩)

#print axioms Network.VectorSource.hole_of_no_patches
end Network.VectorSource
