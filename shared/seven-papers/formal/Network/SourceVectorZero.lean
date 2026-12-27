import Network.SourceVectorFull
import Network.ZeroDimension

namespace Network.VectorSource

open Set Relation MeasureTheory
variable {m : ℕ}

private abbrev LocalChain {K : Set (Block m)} (x : K) (R r : ℝ) (y : K) :=
  ReflTransGen (fun a b : K => dist a.val b.val ≤ r ∧ dist b.val x.val ≤ R) x y

private theorem chain_first_exit {K : Set (Block m)} {x y : K} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (h : ChainAt r x y) :
    (LocalChain x R r y ∧ dist y.val x.val ≤ R) ∨
      ∃ z : K, R < dist z.val x.val ∧ LocalChain x (R+r) r z := by
  induction h with
  | refl => exact Or.inl ⟨ReflTransGen.refl, by simpa using hR⟩
  | @tail w y _ hwy ih =>
    rcases ih with ⟨hw, hwR⟩ | ⟨z, hz, hzc⟩
    · by_cases hy : dist y.val x.val ≤ R
      · exact Or.inl ⟨hw.tail ⟨hwy, hy⟩, hy⟩
      · exact Or.inr ⟨y, lt_of_not_ge hy,
          (ReflTransGen.mono (fun _ _ (hs : _ ∧ _) =>
            ⟨hs.1, hs.2.trans (show R ≤ R+r by linarith)⟩) x w hw).tail
            ⟨hwy, (dist_triangle y.val w.val x.val).trans (by
              rw [dist_comm y.val w.val]; linarith)⟩⟩
    · exact Or.inr ⟨z, hz, hzc⟩

private theorem between_dist_le {a b z r : ℝ} (hz : z ∈ uIcc a b) (h : dist a b ≤ r) :
    dist z b ≤ r := by
  rw [mem_uIcc] at hz
  rw [Real.dist_eq, abs_le] at h ⊢
  rcases hz with ⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩ <;> constructor <;> linarith [h.1,h.2]

private theorem localChain_cover_interval {K : Set (Block m)} {x y : K} {R r : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : LocalChain x R r y) (T : Finset (Block m))
    (hT : ∀ z ∈ K ∩ Metric.closedBall x.val R, ∃ c ∈ T, dist z c ≤ r) :
    uIcc (0:ℝ) (dist y.val x.val) ⊆ ⋃ c ∈ T, Metric.closedBall (dist c x.val) (2*r) := by
  induction h with
  | refl =>
    intro z hz
    have he : z = 0 := by simpa using hz
    subst z
    obtain ⟨c, hc, hcx⟩ := hT x.val ⟨x.property, by simpa using hR⟩
    exact mem_iUnion₂.mpr ⟨c, hc, (show dist (0:ℝ) (dist c x.val) ≤ 2*r by rw [dist_comm,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_comm c]; linarith)⟩
  | @tail w y _ hwy ih =>
    intro z hz
    rcases uIcc_subset_uIcc_union_uIcc (b := dist w.val x.val) hz with h | h
    · exact ih h
    · obtain ⟨c, hc, hcy⟩ := hT y.val ⟨y.property, hwy.2⟩
      have hzy := between_dist_le h ((dist_dist_dist_le_left _ _ _).trans hwy.1)
      have hd : dist (dist y.val x.val) (dist c x.val) ≤ r := (dist_dist_dist_le_left _ _ _).trans hcy
      exact mem_iUnion₂.mpr ⟨c, hc, (dist_triangle z (dist y.val x.val) (dist c x.val)).trans (by linarith)⟩

private theorem localChain_length {K : Set (Block m)} {x y : K} {R r : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : LocalChain x R r y) (T : Finset (Block m))
    (hT : ∀ z ∈ K ∩ Metric.closedBall x.val R, ∃ c ∈ T, dist z c ≤ r) :
    dist y.val x.val ≤ (T.card : ℝ) * (4 * r) := by
  have hsub := localChain_cover_interval hr hR h T hT
  have hlen : volume (uIcc (0:ℝ) (dist y.val x.val)) ≤ ∑ t ∈ T, volume (Metric.closedBall (dist t x.val) (2*r)) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hu : volume (uIcc (0:ℝ) (dist y.val x.val)) = ENNReal.ofReal (dist y.val x.val) := by
    rw [uIcc_of_le dist_nonneg,Real.volume_Icc,sub_zero]
  rw [hu] at hlen
  simp_rw [Real.volume_closedBall, show (2:ℝ)*(2*r) = 4*r by ring,
    Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul] at hlen
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlen

/-- A uniform Assouad upper exponent below one prevents a small-jump chain
    in the source from having large diameter. -/
theorem subcritical_chain_bound {K : Set (Block m)} {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1)
    (hK : AssouadCover K u) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r > (0 : ℝ), ∀ x y : K, ChainAt r x y →
      dist x.val y.val ≤ D * r := by
  obtain ⟨A, hA, hcover⟩ := hK
  let E := 4*A*(2:ℝ)^u + 1
  have hE : 1 ≤ E := le_add_of_nonneg_left (by positivity)
  let D := E ^ ((1-u)⁻¹)
  have hDu : D ^ (1-u) = E := by
    dsimp [D]
    rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ (by linarith : 1-u ≠ 0),
      Real.rpow_one]
  have hD : 1 ≤ D := Real.one_le_rpow hE (inv_nonneg.mpr (by linarith))
  have hp : (D+1)^u ≤ (2:ℝ)^u * D^u := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ D)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hu₀
  have hinder : 4*A*(D+1)^u < D := calc
    _ ≤ 4*A*((2:ℝ)^u * D^u) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ < E * D^u := by
      rw [← mul_assoc]
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (by linarith) _)
      dsimp [E]
      linarith
    _ = D := by
      rw [← hDu, ← Real.rpow_add (by linarith : 0 < D)]
      simp
  refine ⟨D, hD, ?_⟩
  intro r hr x y hxy
  by_contra! hcontra
  rw [dist_comm] at hcontra
  rcases chain_first_exit (show 0 ≤ D*r by positivity) hr.le hxy with h | ⟨z, hz, hzc⟩
  · exact (not_lt_of_ge h.2) hcontra
  · have hr' : r < D*r+r := by nlinarith [mul_pos (show 0 < D by linarith) hr]
    obtain ⟨T, hcard, hT⟩ := hcover x.val x.property (D*r+r) r hr hr'
    have hratio : (D*r+r)/r = D+1 := by field_simp
    rw [hratio] at hcard
    have hlen := localChain_length hr.le (by linarith) hzc T hT
    have hle := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4*r by positivity)
    have hlt := mul_lt_mul_of_pos_right hinder hr
    ring_nf at hle hlt
    linarith


theorem ud_of_subcritical (K : Set (Block m)) (hd : assouadDim K < 1) :
    UniformlyDisconnected K := by
  obtain ⟨u,hu,h⟩ := exists_between hd
  obtain ⟨hn,hc⟩ := assouad_cover_above hu
  exact subcritical_chain_bound hn h hc

variable {s n : ℕ} (G : Topology s n)

/-- The source vector rate is unchanged. The finite zero-error diagram
    fixes which wires are available. -/
theorem zero_positive_budgets {K : Set (Block m)} (hK : IsCompact K)
    (hd : assouadDim K = 0)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Discrete G d b 2 2) (hf : ZeroError G f)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ((normalized G d b N).1,fun w => ε * (normalized G d b N).2 w) ∈ ExactRegion G K := by
  have h := finite_discrete_assouad_upper G hK (v := ε) (by rwa [hd]) hε (ud_of_subcritical K (by rw [hd]; norm_num))
    f hf (div_pos hN hε)
  have he : scaleSource G ε⁻¹ (normalized G d b (N/ε)) =
      ((normalized G d b N).1,fun w => ε * (normalized G d b N).2 w) := by
    apply Prod.ext <;> funext i <;> simp only [scaleSource,normalized] <;> field_simp
  exact he ▸ h

#print axioms Network.VectorSource.zero_positive_budgets
#print axioms Network.zero_dimension_positive_budgets
end Network.VectorSource
