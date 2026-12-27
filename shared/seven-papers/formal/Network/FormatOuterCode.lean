import Network.FormatOuterBook
import Network.FormatIndex

namespace Network

open Set Finset MeasureTheory
open scoped ENNReal

variable {s d b a W t bw : ℕ} {S : SideInfo s}

theorem format_misses_nonneg (x y : Fin d → Fin a) : 0 ≤ misses x y := by
  unfold misses
  apply Finset.sum_nonneg
  intro k _
  split <;> norm_num

private noncomputable def formatHammingRead (w : Digits 2 t → Digits a d) (τ : ℝ)
    (z : Digits a d) : Digits 2 t :=
  if h : ∃ u, misses (w u) z ≤ τ*d then h.choose else 0

private theorem formatHammingRead_correct (w : Digits 2 t → Digits a d) {τ : ℝ}
    (hw : ∀ u v, u ≠ v → (2*τ)*d < misses (w u) (w v)) {u : Digits 2 t} {z : Digits a d}
    (hu : misses (w u) z ≤ τ*d) : formatHammingRead w τ z = u := by
  classical
  have he : ∃ u, misses (w u) z ≤ τ*d := ⟨u, hu⟩
  unfold formatHammingRead
  rw [dite_eq_left he]
  by_contra hne
  have hlt := hw he.choose u hne
  have ht := misses_triangle (w he.choose) z (w u)
  rw [misses_comm z (w u)] at ht
  linarith [he.choose_spec]

set_option maxHeartbeats 900000 in
/-- Finite-resolution conversion from actual raw-side reconstructions to a
    uniform binary block-error code. The low-cost representatives for each
    group are chosen independently of the other groups' message values. -/
theorem format_outer_to_binary {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : Set ℝ} (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    (Q : ℝ → Fin a) (hQ : Measurable Q) (hd : 0 < d) (hD : 16*a ≤ d)
    {τ : ℝ} (hτ : 0 < τ)
    (ht : t*Real.log 2 ≤ d*(shannon (atomMass μ Q)-6-(2*τ)*Real.log ((a : ℝ)+1)))
    [NeZero W] (hw : W^b ≤ 2^bw)
    (send : (Fin s → Block d) → Digits W b)
    (recv : (i : Fin s) → Digits W b × ((j : S i) → Block d) → Digits a d)
    (hm : ∀ i, Measurable (fun x : Fin s → Block d => recv i (send x, fun j => x j))) :
    ∃ f : IndexBinary S t bw,
      1 - formatIndexSuccessProbability f ≤
      (2 : ℝ)^s *
        (∫⁻ x, ENNReal.ofReal ((∑ i, misses (wordLabel Q (x i)) (recv i (send x, fun j => x j))) /
          (τ*d)) ∂iidSource μ (fun _ : Fin s => d)).toReal := by
  classical
  let X := Fin s → Block d
  let ν := iidSource μ (fun _ : Fin s => d)
  let loss (x : X) (i : Fin s) := misses (wordLabel Q (x i)) (recv i (send x, fun j => x j))
  let cost (x : X) := ENNReal.ofReal ((∑ i, loss x i)/(τ*d))
  have hdm : (0 : ℝ) < d := by exact_mod_cast hd
  have hτd : 0 < τ*(d : ℝ) := mul_pos hτ hdm
  have hm' (i : Fin s) : Measurable (fun x => loss x i) :=
    (measurable_of_finite (fun z : Digits a d × Digits a d => misses z.1 z.2)).comp
      (((measurable_wordLabel hQ).comp (measurable_pi_apply i)).prodMk (hm i))
  have hg : Measurable cost :=
    ((Finset.measurable_sum _ (fun i _ => hm' i)).div_const _).ennreal_ofReal
  let GoodBook (e : Digits 2 t → Block d) : Prop :=
    (∀ u k, e u k ∈ K) ∧
      ∀ u v, u ≠ v → (2*τ)*d < misses (wordLabel Q (e u)) (wordLabel Q (e v))
  obtain ⟨E, hE, hcost⟩ := product_selection
    (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ))
    (fun _ => GoodBook) (fun i g hg => by
      obtain ⟨e, he, hsep, hc⟩ := format_choose_outer_book hK hμ Q hQ hd hD
        (show 0 ≤ 2*τ by positivity) ht g hg
      exact ⟨e, ⟨he, hsep⟩, hc⟩) cost hg
  obtain ⟨pack⟩ : Nonempty (Digits W b ↪ Digits 2 bw) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using hw)
  let raw (x : Fin s → Digits 2 t) : X := fun i => E i (x i)
  let f : IndexBinary S t bw := ⟨fun x => pack (send (raw x)), fun i z =>
    formatHammingRead (fun u => wordLabel Q (E i u)) τ
      (recv i (Function.invFun pack z.1, fun j => E j (z.2 j)))⟩
  let Bad := Finset.univ.filter (fun x => ¬ FormatIndexSuccess f x)
  have hbad (x : Fin s → Digits 2 t) (hx : x ∈ Bad) : 1 ≤ cost (raw x) := by
    obtain ⟨i, hi⟩ := not_forall.mp (mem_filter.mp hx).2
    have hfail : τ*d < loss (raw x) i := by
      by_contra! he
      apply hi
      change formatHammingRead (fun u => wordLabel Q (E i u)) τ
        (recv i (Function.invFun pack (pack (send (raw x))), fun j => E j (x j))) = x i
      rw [Function.leftInverse_invFun pack.injective]
      exact formatHammingRead_correct _ (hE i).2 he
    have hs := Finset.single_le_sum (f := loss (raw x)) (fun _ _ => format_misses_nonneg _ _)
      (Finset.mem_univ i)
    have hle : (1 : ℝ) ≤ (∑ j, loss (raw x) j)/(τ*d) :=
      (le_div_iff₀ hτd).mpr (by simpa using hfail.le.trans hs)
    simpa only [cost, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle
  have hcount : (Bad.card : ℝ≥0∞) ≤ (Fintype.card (Fin s → Digits 2 t) : ℝ≥0∞)*2^s *
      ∫⁻ x, cost x ∂ν := calc
    _ = ∑ x ∈ Bad, (1 : ℝ≥0∞) := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ Bad, cost (raw x) := Finset.sum_le_sum hbad
    _ ≤ ∑ x : Fin s → Digits 2 t, cost (raw x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
    _ ≤ _ := hcost
  have hbdd (x : X) : cost x ≤ ENNReal.ofReal ((s : ℝ)/τ) := by
    have hl (i : Fin s) : loss x i ≤ (d : ℝ) := by
      unfold loss misses
      calc
        _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ => by split <;> norm_num
        _ = _ := by simp
    change ENNReal.ofReal ((∑ i, loss x i)/(τ*d)) ≤ _
    apply ENNReal.ofReal_le_ofReal
    have hh : ∑ i, loss x i ≤ ∑ _ : Fin s, (d : ℝ) := Finset.sum_le_sum fun i _ => hl i
    have he : ∑ i, loss x i ≤ (s : ℝ)*d := by simpa [nsmul_eq_mul] using hh
    apply (div_le_iff₀ hτd).mpr
    rw [show (s : ℝ)/τ*(τ*d) = (s : ℝ)*d by field_simp]
    exact he
  have hfin : (∫⁻ x, cost x ∂ν) ≠ ∞ := by
    have hb := lintegral_mono (μ := ν) hbdd
    rw [lintegral_const, measure_univ, mul_one] at hb
    exact (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne
  refine ⟨f, ?_⟩
  have hpart : (univ.filter (FormatIndexSuccess f)).card + Bad.card =
      Fintype.card (Fin s → Digits 2 t) := by
    simpa [Bad] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (FormatIndexSuccess f)
  have htot : (0 : ℝ) < Fintype.card (Fin s → Digits 2 t) := by
    exact_mod_cast Fintype.card_pos
  have hreal := ENNReal.toReal_mono (by finiteness :
    (Fintype.card (Fin s → Digits 2 t) : ℝ≥0∞)*2^s * (∫⁻ x, cost x ∂ν) ≠ ∞) hcount
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  unfold formatIndexSuccessProbability
  rw [← div_self htot.ne', ← sub_div]
  apply (div_le_iff₀ htot).mpr
  let N : ℝ := Fintype.card (Fin s → Digits 2 t)
  let T : ℝ := (∫⁻ x, cost x ∂ν).toReal
  have hp : ((univ.filter (FormatIndexSuccess f)).card : ℝ) + (Bad.card : ℝ) = N := by
    dsimp [N]
    exact_mod_cast hpart
  change N - ((univ.filter (FormatIndexSuccess f)).card : ℝ) ≤ (2:ℝ)^s*T*N
  change (Bad.card : ℝ) ≤ N*(2:ℝ)^s*T at hreal
  rw [show (2:ℝ)^s*T*N = N*(2:ℝ)^s*T by ring]
  linarith only [hp, hreal]

#print axioms Network.format_outer_to_binary

end Network
