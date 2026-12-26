import SectorGrid.WeightedLaw
import SignalGrid.Grid

namespace Journal.SectorGrid

open Gaussian Profitable SignalGrid MeasureTheory Set
open scoped Function

noncomputable section

/-- A finite family of nonempty separated cells in scaled signal space. -/
structure Sectors (d : ℕ) (sep diam : ℝ) where
  count : ℕ
  cell : Fin count → Set (Signal d)
  nonempty : ∀ i, (cell i).Nonempty
  measurable : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (Disjoint on cell)
  diameter_le : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y ≤ diam
  separation_le : ∀ i j, i ≠ j → ∀ x ∈ cell i, ∀ y ∈ cell j, sep ≤ dist x y

variable {d : ℕ} {sep diam : ℝ}

def Sectors.region (C : Sectors d sep diam) : Set (Signal d) :=
  ⋃ i, C.cell i

theorem Sectors.region_measurable (C : Sectors d sep diam) : MeasurableSet C.region :=
  MeasurableSet.iUnion C.measurable

def Sectors.keptEvent (C : Sectors d sep diam) (t : ℝ) (G : Set (Transcript d)) :
    Set (Transcript d) :=
  G ∩ scaledSender t ⁻¹' C.region

def Sectors.omittedEvent (C : Sectors d sep diam) (t : ℝ) (G : Set (Transcript d)) :
    Set (Transcript d) :=
  G \ scaledSender t ⁻¹' C.region

theorem Sectors.keptEvent_measurable (C : Sectors d sep diam) (t : ℝ)
    {G : Set (Transcript d)} (hG : MeasurableSet G) : MeasurableSet (C.keptEvent t G) :=
  hG.inter (C.region_measurable.preimage (scaledSender_measurable d t))

theorem Sectors.omittedEvent_measurable (C : Sectors d sep diam) (t : ℝ)
    {G : Set (Transcript d)} (hG : MeasurableSet G) : MeasurableSet (C.omittedEvent t G) :=
  hG.diff (C.region_measurable.preimage (scaledSender_measurable d t))

/-- Split the original effort into its kept and omitted contributions and
control the omitted effort relative to the original. -/
structure EffortRetention (C : Sectors d sep diam) (σ Δ t : ℝ) (p : NonSignalingPolicy d)
    (G : Set (Transcript d)) : Prop where
  split : effortOn σ p (C.keptEvent t G) + effortOn σ p (C.omittedEvent t G) = effortOn σ p G
  omitted_nonneg : 0 ≤ effortOn σ p (C.omittedEvent t G)
  omitted_le : effortOn σ p (C.omittedEvent t G) ≤ Δ * effortOn σ p G

theorem EffortRetention.kept_ge {C : Sectors d sep diam} {σ Δ t : ℝ} {p : NonSignalingPolicy d}
    {G : Set (Transcript d)} (h : EffortRetention C σ Δ t p G) :
    (1 - Δ) * effortOn σ p G ≤ effortOn σ p (C.keptEvent t G) := by
  linarith only [h.split, h.omitted_le]

private theorem retains_of_weighted_loss {C : Sectors d sep diam} {σ η ε t Δ : ℝ}
    {p : NonSignalingPolicy d} (hp : FiniteActionMoments σ p)
    (h : (weightedSignalLaw σ η ε t p).real C.regionᶜ ≤
      Δ * (weightedSignalLaw σ η ε t p).real univ) :
    EffortRetention C σ Δ t p (retainedEvent d σ η ε t) := by
  let μ := weightedSignalLaw σ η ε t p
  have : IsFiniteMeasure μ := weightedSignalLaw_finite σ η ε t p hp
  have hkept : μ.real C.region = effortOn σ p (C.keptEvent t (retainedEvent d σ η ε t)) :=
    weightedSignalLaw_real_apply σ η ε t p hp C.region_measurable
  have homitted : μ.real C.regionᶜ = effortOn σ p (C.omittedEvent t (retainedEvent d σ η ε t)) :=
    weightedSignalLaw_real_apply σ η ε t p hp C.region_measurable.compl
  have htotal := weightedSignalLaw_real_univ σ η ε t p hp
  have hsplit := measureReal_add_measureReal_compl (μ := μ) C.region_measurable
  rw [hkept, homitted, htotal] at hsplit
  exact ⟨hsplit, homitted ▸ measureReal_nonneg, homitted ▸ htotal ▸ h⟩

private theorem gridConstant_pos (d : ℕ) : 0 < gridConstant d :=
  (pow_pos (by norm_num : (0 : ℝ) < 3) d).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))

/-- For all physical tariffs, a uniformly bounded number of separated sectors
retains at least the prescribed fraction of actual positive effort. The
partition may depend on the policy; its separation and count bound do not. -/
theorem exists_effort_sectors (d : ℕ) {σ Δ ρ : ℝ} (hσ : 1 / 2 < σ)
    (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    ∃ s > (0 : ℝ), ∃ N : ℕ,
      ∀ (η ε t : ℝ), ε < 1 / 8 → 0 < t → t < 1 →
        ∀ p : NonSignalingPolicy d, FiniteActionMoments σ p →
          ∃ C : Sectors d s ρ, C.count ≤ N ∧
            EffortRetention C σ Δ t p (retainedEvent d σ η ε t) := by
  let L := signalRadius σ + 1 / 4
  have hL : 0 ≤ L := by dsimp [L]; linarith [signalRadius_gt_two hσ]
  let K := gridConstant d
  have hK : 0 < K := gridConstant_pos d
  let r := ρ / K
  have hr : 0 < r := div_pos hρ hK
  let s := min (r / 4) (Δ * r / K)
  have hs : 0 < s := lt_min (by positivity) (div_pos (mul_pos hΔ hr) hK)
  have hloss : K * (s / r) ≤ Δ := by
    rw [mul_comm K, ← le_div_iff₀ hK, div_le_iff₀ hr]
    exact (min_le_right _ _).trans_eq (by ring)
  let N := ⌈K * (1 + L / r) ^ d⌉₊
  refine ⟨s, hs, N, ?_⟩
  intro η ε t hε ht ht₁ p hp
  let μ := weightedSignalLaw σ η ε t p
  have : IsFiniteMeasure μ := weightedSignalLaw_finite σ η ε t p hp
  obtain ⟨a, F, _, hF, hdisj, hdiam, hsep, hmass, hnum⟩ :=
    exists_separated_grid μ hL hr hs.le (min_le_left _ _) (weightedSignalLaw_support p ht ht₁ hε)
  let e : Fin F.card ≃ ↑F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let C : Sectors d s ρ := {
    count := F.card
    cell := fun i => gridCell a L r s (e i).1
    nonempty := fun i => (hF (e i).1 (e i).2).1
    measurable := fun i => (hF (e i).1 (e i).2).2
    disjoint := fun i j hij => hdisj (fun he => hij (e.injective (Subtype.ext he)))
    diameter_le := fun i x hx y hy => (hdiam (e i).1 x hx y hy).trans_eq (by
      change K * (ρ / K) = ρ
      rw [mul_comm K, div_mul_cancel₀ _ hK.ne'])
    separation_le := fun i j hij x hx y hy =>
      hsep (e i).1 (e j).1 (fun he => hij (e.injective (Subtype.ext he))) x hx y hy }
  have hregion : C.region = ⋃ k ∈ F, gridCell a L r s k := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨(e i).1, mem_iUnion.2 ⟨(e i).2, hi⟩⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨hkF, hxk⟩ := mem_iUnion.1 hk
      obtain ⟨i, hi⟩ := e.surjective ⟨k, hkF⟩
      exact mem_iUnion.2 ⟨i, by
        change x ∈ gridCell a L r s (e i).1
        simpa only [hi] using hxk⟩
  refine ⟨C, ?_, retains_of_weighted_loss hp ?_⟩
  · exact_mod_cast hnum.trans (Nat.le_ceil _)
  · rw [hregion]
    exact hmass.trans (mul_le_mul_of_nonneg_right hloss measureReal_nonneg)

#print axioms EffortRetention.kept_ge
#print axioms exists_effort_sectors

end
end Journal.SectorGrid
