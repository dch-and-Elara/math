import Network.FormatLawRates

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s m d b B : ℕ} {S : SideInfo s} {D : FormatDefinability}

private noncomputable def formatLawPad (h : b ≤ B) (f : IndexCode S d b (Block m) ℝ) :
    IndexCode S d B (Block m) ℝ where
  send x k := if h' : k.val < b then f.send x ⟨k.val,h'⟩ else 0
  decode i y := f.decode i (fun k => y.1 (Fin.castLE h k),y.2)

private theorem format_law_pad_win (h : b ≤ B) (f : IndexCode S d b (Block m) ℝ) :
    formatLawWin (formatLawPad h f) = formatLawWin f := by
  ext x
  have hs : (fun k => (formatLawPad h f).send x (Fin.castLE h k)) = f.send x := by
    funext k
    simp [formatLawPad]
  change (∀ i, f.decode i ((fun k => (formatLawPad h f).send x (Fin.castLE h k)),fun j => x j) = x i)
    ↔ ∀ i, f.decode i (f.send x,fun j => x j) = x i
  rw [hs]

private theorem format_law_pad_allowed
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (h : b ≤ B) (f : IndexCode S d b (Block m) ℝ) (hf : FormatLawCode D f) :
    FormatLawCode D (formatLawPad h f) := by
  intro i
  let q (y : Block B × ((j : S i) → Fin d → Block m)) := (fun k => y.1 (Fin.castLE h k),y.2)
  have hq : D.Map q := D.pair (D.tuple fun k => D.comp D.fst (D.eval (Fin.castLE h k))) D.snd
  obtain ⟨I,hI,U,g,hcover,hg⟩ := hf i
  exact ⟨I,hI,fun j => q ⁻¹' U j,fun j => g j ∘ q,fun y => hcover (q y),
    fun j => ⟨hpre hq (hg j).1,D.comp hq (hg j).2.1,fun y hy => (hg j).2.2 hy⟩⟩

private theorem format_law_round_rate {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun k => (⌈q*n k⌉₊:ℝ)/(n k:ℝ)) atTop (𝓝 q) := by
  have hnR : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hε := (tendsto_inv_atTop_zero.comp hnR).const_add q
  rw [add_zero] at hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
  · filter_upwards [(tendsto_atTop.1 hnR) 1] with k hk
    have hd : 0 < (n k:ℝ) := zero_lt_one.trans_le hk
    exact (le_div_iff₀ hd).mpr (Nat.le_ceil _)
  · filter_upwards [(tendsto_atTop.1 hnR) 1] with k hk
    have hd : 0 < (n k:ℝ) := zero_lt_one.trans_le hk
    apply (div_le_iff₀ hd).mpr
    rw [add_mul,Function.comp_apply,inv_mul_cancel₀ hd.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hq hd.le)).le

/-- All larger nonnegative limiting rates can be attained by padding
    the actual broadcast with zeros and ignoring the added coordinates. -/
theorem format_law_limits_upward
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    {μ : Measure (Block m)} {a : Bool} {r q : ℝ} (hr : r ∈ FormatLawLimits D S μ a) (hrq : r ≤ q) :
    q ∈ FormatLawLimits D S μ a := by
  obtain ⟨n,b,f,hn,hs,hf,he,hr⟩ := hr
  let B (k : ℕ) := max (b k) ⌈q*n k⌉₊
  let g (k : ℕ) := formatLawPad (le_max_left (b k) ⌈q*n k⌉₊) (f k)
  have hw (k : ℕ) : formatLawWin (g k) = formatLawWin (f k) := format_law_pad_win _ _
  refine ⟨n,B,g,hn,?_,fun k => format_law_pad_allowed hpre _ (f k) (hf k),?_,?_⟩
  · intro k
    apply Measurable.of_eval
    intro j
    by_cases hj : j.val < b k
    · simpa [g,formatLawPad,hj,Function.comp_def] using (measurable_pi_apply (⟨j.val,hj⟩ : Fin (b k))).comp (hs k)
    · simp [g,formatLawPad,hj]
  · simpa only [hw] using he
  · have hr0 : 0 ≤ r := le_of_tendsto_of_tendsto' tendsto_const_nhds hr (fun _ => by positivity)
    have ht := hr.max (format_law_round_rate hn (hr0.trans hrq))
    rw [max_eq_right hrq] at ht
    apply ht.congr
    intro k
    dsimp [B]
    rw [Nat.cast_max, max_div_div_right (Nat.cast_nonneg _)]

/-- Actual width-ratio closures, with every larger rate realized by a
    sequence of padded codes in the same piecewise definable class. -/
theorem format_law_actual_closures {T : FormatLawChartTheory m D}
    (H : FormatLawRateGeometry D T)
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (μ : Measure (Block m)) [IsProbabilityMeasure μ] (L : FormatLayeredAtlas D T μ) :
    closure (FormatLawLimits D S μ false) = Ici (formatAtlasMean L.atlas μ * formatLinearRate S) ∧
    closure (FormatLawLimits D S μ true) = Ici ((formatLawTop L:ℝ) * formatLinearRate S) := by
  have he (a : Bool) : {q | ∃ r ∈ FormatLawLimits D S μ a, r ≤ q} = FormatLawLimits D S μ a :=
    le_antisymm (fun q ⟨r,hr,hq⟩ => format_law_limits_upward hpre hr hq) (fun q hq => ⟨q,hq,le_rfl⟩)
  have h := format_law_closed_rates (S := S) H L
  simpa only [FormatLawClosedRates,he] using h

#print axioms Network.format_law_actual_closures

end Network
