import Gaussian.Bisector
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

namespace Journal.Gaussian.Separation

open Set
open scoped RealInnerProductSpace

variable {ι : Type*} {d : ℕ}

/-- Noise vectors for which every competitor in `S` is at least as near as the sent label. -/
def nearerNoise (e : ι → Signal d) (i : ι) (S : Finset ι) (h : ℝ) : Set (Signal d) :=
  {x | ∀ j ∈ S, dist (h • e i + x) (h • e j) ≤ dist (h • e i + x) (h • e i)}

/-- The limiting centres of `S` do not all fit inside any open unit ball. -/
def noOpenUnitBall (e : ι → Signal d) (S : Finset ι) (a : ℝ) : Prop :=
  ∀ y : Signal d, ∃ j ∈ S, 1 ≤ dist y (a • e j)

/-- The exact bisector inequality also covers ties between identical centres. -/
theorem nearer_iff_inner (u v x : Signal d) :
    dist (u + x) v ≤ dist (u + x) u ↔ ‖v - u‖ ^ 2 / 2 ≤ ⟪v - u, x⟫ := by
  simp only [dist_eq_norm, add_sub_cancel_left]
  rw [show u + x - v = x - (v - u) by abel,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg x), norm_sub_sq_real, real_inner_comm x]
  constructor <;> intro h <;> linarith only [h]

theorem nearerNoise_eq_iInter (e : ι → Signal d) (i : ι) (S : Finset ι) (h : ℝ) :
    nearerNoise e i S h = ⋂ j ∈ S,
      ({x | ‖h • e j - h • e i‖ ^ 2 / 2 ≤ ⟪h • e j - h • e i, x⟫} : Set (Signal d)) := by
  ext x
  simp only [nearerNoise, mem_ofPred_eq, mem_iInter, nearer_iff_inner]

theorem isClosed_nearerNoise (e : ι → Signal d) (i : ι) (S : Finset ι) (h : ℝ) :
    IsClosed (nearerNoise e i S h) := by
  rw [nearerNoise_eq_iInter]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_const.inner continuous_id)

theorem convex_nearerNoise (e : ι → Signal d) (i : ι) (S : Finset ι) (h : ℝ) :
    Convex ℝ (nearerNoise e i S h) := by
  rw [nearerNoise_eq_iInter]
  refine convex_iInter fun j => convex_iInter fun _ => ?_
  apply convex_halfSpace_ge _ (‖h • e j - h • e i‖ ^ 2 / 2)
  refine ⟨fun _ _ => inner_add_right _ _ _, fun c y => real_inner_smul_right _ y c⟩

theorem neg_center_mem_nearerNoise (e : ι → Signal d) (i : ι) (S : Finset ι) (a : ℝ)
    (hu : ∀ j, ‖e j‖ = 1) : -(a • e i) ∈ nearerNoise e i S a := by
  intro j _
  simp only [add_neg_cancel, dist_zero_left, norm_smul, hu, mul_one, le_rfl]

theorem norm_ge_one_of_nearerNoise {e : ι → Signal d} {i : ι} {S : Finset ι} {a : ℝ}
    (hpack : noOpenUnitBall e S a) {x : Signal d} (hx : x ∈ nearerNoise e i S a) : 1 ≤ ‖x‖ := by
  obtain ⟨j, hj, hd⟩ := hpack (a • e i + x)
  have hi := hd.trans (hx j hj)
  simpa only [dist_eq_norm, add_sub_cancel_left] using hi

theorem rescale_mem_nearerNoise {e : ι → Signal d} {i : ι} {S : Finset ι}
    {a H : ℝ} (ha : 0 < a) (hH : 0 < H) {x : Signal d}
    (hx : x ∈ nearerNoise e i S H) : (H / a)⁻¹ • x ∈ nearerNoise e i S a := by
  let k := H / a
  have hk : 0 < k := div_pos hH ha
  have hka : k⁻¹ * H = a := by dsimp [k]; field_simp
  have he (j : ι) : a • e j = k⁻¹ • (H • e j) := by rw [smul_smul, hka]
  have hd (y z : Signal d) : dist (k⁻¹ • y) (k⁻¹ • z) = k⁻¹ * dist y z := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
  intro j hj
  change dist (a • e i + k⁻¹ • x) (a • e j) ≤ dist (a • e i + k⁻¹ • x) (a • e i)
  rw [he i, he j, ← smul_add, hd, hd]
  exact mul_le_mul_of_nonneg_left (hx j hj) (inv_pos.mpr hk).le

/-- The separating direction is chosen from the limiting centres once. The
factor `b ≥ 1` is the distance from zero to their closed convex noise region. -/
theorem nearerNoise_fixed_halfspace {e : ι → Signal d} {i : ι} {S : Finset ι} {a : ℝ}
    (ha : 0 < a) (hu : ∀ j, ‖e j‖ = 1) (hpack : noOpenUnitBall e S a) :
    ∃ u : Signal d, ‖u‖ = 1 ∧ ∃ b : ℝ, 1 ≤ b ∧ ∀ H > 0,
      nearerNoise e i S H ⊆ {x | (H / a) * b ≤ projection 1 u x} := by
  let K := nearerNoise e i S a
  have hnonempty : K.Nonempty := ⟨_, neg_center_mem_nearerNoise e i S a hu⟩
  have hclosed : IsClosed K := isClosed_nearerNoise e i S a
  have hconvex : Convex ℝ K := convex_nearerNoise e i S a
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hnonempty hclosed.isComplete hconvex 0
  have hpn : 1 ≤ ‖p‖ := norm_ge_one_of_nearerNoise hpack hp
  have hpp : 0 < ‖p‖ := zero_lt_one.trans_le hpn
  let u := ‖p‖⁻¹ • p
  have hun : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpp), inv_mul_cancel₀ hpp.ne']
  have hs (y : Signal d) (hy : y ∈ K) : ‖p‖ ≤ projection 1 u y := by
    have hh := (norm_eq_iInf_iff_real_inner_le_zero hconvex hp).mp hmin y hy
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hh
    unfold projection u
    rw [div_one, real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hpp]
    nlinarith only [hh]
  refine ⟨u, hun, ‖p‖, hpn, fun H hH x hx => ?_⟩
  have hk : 0 < H / a := div_pos hH ha
  have h := hs _ (rescale_mem_nearerNoise ha hH hx)
  unfold projection at h ⊢
  rw [div_one, real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hk, mul_comm ‖p‖] at h
  simpa only [mem_ofPred_eq, div_one] using h

theorem nearerNoise_subset_skipCut {e : ι → Signal d} {i : ι} {S : Finset ι} {σ : ℝ}
    (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1) (hpack : noOpenUnitBall e S (signalRadius σ)) :
    ∃ u : Signal d, ‖u‖ = 1 ∧ ∀ z R, 0 < Threshold.height σ R z →
      nearerNoise e i S (Threshold.height σ R z) ⊆ {x | skipCut σ z R ≤ projection 1 u x} := by
  have ha : 0 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
  obtain ⟨u, hu₀, b, hb, h⟩ := nearerNoise_fixed_halfspace (i := i) ha hu hpack
  refine ⟨u, hu₀, fun z R hh x hx => ?_⟩
  have hk : 0 ≤ Threshold.height σ R z / signalRadius σ := div_nonneg hh.le ha.le
  exact (by simpa only [skipCut, mul_one] using mul_le_mul_of_nonneg_left hb hk :
    skipCut σ z R ≤ (Threshold.height σ R z / signalRadius σ) * b).trans (h _ hh hx)

end Journal.Gaussian.Separation
