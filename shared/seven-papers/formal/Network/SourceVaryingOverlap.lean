import Network.SourceVaryingCells
import Network.SourceGrid

namespace Network.Cantor.Varying.Profile
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

variable (P : Profile)

theorem leftEnd_gap {n : ℕ} {u v : Fin n → Fin 2} (h : u ≠ v) :
    P.len n < dist (P.leftEnd (prefixBits u) n) (P.leftEnd (prefixBits v) n) := by
  let a := P.leftEnd (prefixBits u) n
  let b := P.leftEnd (prefixBits v) n
  have hpos := (P.len_pos n).le
  have hd := Set.disjoint_left.mp (P.cells_disjoint n h)
  rw [Real.dist_eq]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    by_contra! hh
    exact hd (a := b) (show b ∈ Icc a (a+P.len n) from ⟨hab,by linarith⟩)
      (show b ∈ Icc b (b+P.len n) from ⟨le_rfl,by linarith⟩)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    by_contra! hh
    exact hd (a := a) (show a ∈ Icc a (a+P.len n) from ⟨le_rfl,by linarith⟩)
      (show a ∈ Icc b (b+P.len n) from ⟨hab,by linarith⟩)

/-- The number of equal-length disjoint cells meeting an interval is bounded
    using their left endpoints, even when their gaps are arbitrarily small. -/
theorem cells_meeting (n : ℕ) (z R : ℝ) (hR : 0 ≤ R) :
    ∃ T : Finset (Fin n → Fin 2), (T.card:ℝ) ≤ 2*(R/P.len n+1)+2 ∧
      ∀ w, (P.cell n w ∩ Metric.closedBall z R).Nonempty → w ∈ T := by
  classical
  let a (w : Fin n → Fin 2) := P.leftEnd (prefixBits w) n / P.len n
  have hl := P.len_pos n
  have hrad : 0 ≤ R/P.len n+1 := by positivity
  obtain ⟨J,hJ,hcover⟩ := Source.floor_range (z/P.len n) _ hrad
  let T := Finset.univ.filter fun w => ⌊a w⌋ ∈ J
  have hinj : Function.Injective (fun w => ⌊a w⌋) := by
    intro u v he
    change ⌊a u⌋ = ⌊a v⌋ at he
    by_contra hn
    have hg := P.leftEnd_gap hn
    have ha : dist (a u) (a v) < 1 := by
      rw [Real.dist_eq,abs_lt]
      have hu := Int.floor_le (a u)
      have hu' := Int.lt_floor_add_one (a u)
      have hv := Int.floor_le (a v)
      have hv' := Int.lt_floor_add_one (a v)
      rw [he] at hu hu'
      exact ⟨by linarith,by linarith⟩
    unfold a at ha
    rw [Real.dist_eq,div_sub_div_same,abs_div,abs_of_pos hl,div_lt_one hl,← Real.dist_eq] at ha
    exact hg.not_ge ha.le
  refine ⟨T,(Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun w => ⌊a w⌋)
    (fun w hw => (Finset.mem_filter.mp hw).2) hinj.injOn)).trans hJ,?_⟩
  intro w hw
  obtain ⟨x,hx,hxz⟩ := hw
  change x ∈ Icc (P.leftEnd (prefixBits w) n) (P.leftEnd (prefixBits w) n+P.len n) at hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcover (a w) ?_⟩
  have hdist : dist (P.leftEnd (prefixBits w) n) z ≤ P.len n + R := by
    refine (dist_triangle _ x _).trans (add_le_add ?_ hxz)
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  unfold a
  rw [Real.dist_eq,div_sub_div_same,abs_div,abs_of_pos hl,← Real.dist_eq]
  apply (div_le_iff₀ hl).mpr
  rwa [add_mul,div_mul_cancel₀ _ hl.ne',one_mul,add_comm]

theorem ball_mass (n : ℕ) (z R : ℝ) (hR : 0 ≤ R) :
    P.law (Metric.closedBall z R) ≤
      ENNReal.ofReal (2*(R/P.len n+1)+2) * ((2:ℝ≥0∞)⁻¹)^n := by
  classical
  obtain ⟨T,hT,hcover⟩ := P.cells_meeting n z R hR
  have hs : ∀ᵐ x ∂P.law, x ∈ P.carrier := mem_ae_iff.mpr P.law_supported
  calc
    _ ≤ P.law (⋃ w ∈ T, P.cell n w) := by
      apply measure_mono_ae
      filter_upwards [hs] with x hx hb
      obtain ⟨y,rfl⟩ := hx
      have hy := P.mem_own_cell y n
      exact mem_iUnion₂.mpr ⟨_,hcover _ ⟨_,hy,hb⟩,hy⟩
    _ ≤ _ := by
      rw [← Finset.set_biUnion_coe]
      refine (measure_biUnion_finset_le _ _).trans ?_
      simp_rw [P.cell_mass]
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_left
      simpa using ENNReal.ofReal_le_ofReal hT

#print axioms Network.Cantor.Varying.Profile.ball_mass
end Network.Cantor.Varying.Profile
