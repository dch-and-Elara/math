import Network.DecoderOnly
import Network.Robust
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.Floor

namespace Network

open Set MeasureTheory Function
open scoped ENNReal NNReal

variable {s d b : ℕ} {S : SideInfo s}

noncomputable def formatShiftedIndex (c a x : ℝ) : ℤ :=
  ⌊(x - c) / a⌋

/-- Distance from both endpoints of the cell containing the true scalar. -/
def FormatCellMargin (c a t x : ℝ) : Prop :=
  c + a * formatShiftedIndex c a x + t ≤ x ∧
    x ≤ c + a * (formatShiftedIndex c a x + 1) - t

theorem format_round_stable {c a t x y : ℝ} (ha : 0 < a)
    (hx : FormatCellMargin c a t x) (hy : |y - x| < t) :
    formatShiftedIndex c a y = formatShiftedIndex c a x := by
  let k := formatShiftedIndex c a x
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  have h₁ : (k : ℝ) ≤ (y - c) / a := (le_div_iff₀ ha).mpr (by
    have hh : c + a * k + t ≤ x := hx.1
    nlinarith)
  have h₂ : (y - c) / a < ((k+1 : ℤ) : ℝ) := (div_lt_iff₀ ha).mpr (by
    push_cast
    have h := hx.2
    change x ≤ c + a * ((k : ℝ) + 1) - t at h
    nlinarith)
  exact le_antisymm (Int.lt_add_one_iff.mp (Int.floor_lt.mpr h₂)) (Int.le_floor.mpr h₁)

noncomputable def formatWireLabel (η R : ℝ) (w : Block b) :
    Digits (2*⌈R / η⌉₊+1) b :=
  fun k => gridLabel ⌈R / η⌉₊ 0 η (w k)

noncomputable def formatWireRead (η R : ℝ) (w : Digits (2*⌈R / η⌉₊+1) b) : Block b :=
  fun k => gridValue 0 η (w k)

theorem formatWire_dist {R η : ℝ} {w : Block b} (hη : 0 < η)
    (hR : ∀ k, |w k| ≤ R) :
    dist (formatWireRead η R (formatWireLabel η R w)) w ≤ η := by
  have hbudget : R ≤ η * (⌈R / η⌉₊ : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  apply (dist_pi_le_iff hη.le).2
  intro k
  have hk : dist (w k) 0 ≤ η * (⌈R / η⌉₊ : ℝ) := by
    simpa [Real.dist_eq] using (hR k).trans hbudget
  change dist (gridValue 0 η (gridLabel ⌈R / η⌉₊ 0 η (w k))) (w k) ≤ η
  rw [gridLabel_value _ _ _ hη hk]
  exact gridRound_error 0 (w k) hη

/-- Finite-resolution use of an actual decoder-only code. Its wire has the
    explicit finite alphabet above, and decoders retain genuine raw sides. -/
theorem format_quantized_reconstruction {R η a c t : ℝ} {L : NNReal}
    (f : IndexCode S d b ℝ ℝ) (hL : DecoderGains f L) (hb : EncoderBound f R)
    (hη : 0 < η) (ha : 0 < a) (hgain : (L : ℝ) * η ≤ t/2)
    (x : Fin s → Block d) (hx : ∀ i k, x i k ∈ Icc 0 1) (i : Fin s) (k : Fin d)
    (hm : FormatCellMargin c a t (x i k))
    (herr : dist (f.decode i (f.send x, fun j => x j) k) (x i k) < t/2) :
    formatShiftedIndex c a (f.decode i
      (formatWireRead η R (formatWireLabel η R (f.send x)), fun j => x j) k) =
      formatShiftedIndex c a (x i k) := by
  let w := f.send x
  let w' := formatWireRead η R (formatWireLabel η R w)
  let side := fun j : S i => x j
  have hw : dist w' w ≤ η := formatWire_dist hη (hb x hx)
  have hd : dist (f.decode i (w',side)) (f.decode i (w,side)) ≤ (L : ℝ)*η :=
    ((hL i).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hw) L.coe_nonneg)
  have hD := ((dist_le_pi_dist _ _ k).trans hd).trans hgain
  have htri := dist_triangle (f.decode i (w',side) k) (f.decode i (w,side) k) (x i k)
  apply format_round_stable ha hm
  change |f.decode i (w',side) k - x i k| < t
  rw [← Real.dist_eq]
  linarith

/-- Pointwise Hamming cost is paid either by a boundary coordinate or by
    the squared reconstruction loss at the original unquantized receiver. -/
theorem format_hamming_coordinate {R η a c t : ℝ} {L : NNReal}
    (f : IndexCode S d b ℝ ℝ) (hL : DecoderGains f L) (hb : EncoderBound f R)
    (hη : 0 < η) (ha : 0 < a) (ht : 0 < t) (hgain : (L : ℝ) * η ≤ t/2)
    (x : Fin s → Block d) (hx : ∀ i k, x i k ∈ Icc 0 1) (i : Fin s) (k : Fin d) :
    open Classical in
    (if formatShiftedIndex c a (f.decode i
      (formatWireRead η R (formatWireLabel η R (f.send x)), fun j => x j) k) =
      formatShiftedIndex c a (x i k) then (0 : ℝ) else 1) ≤
    (if FormatCellMargin c a t (x i k) then 0 else 1) +
      (f.decode i (f.send x, fun j => x j) k - x i k)^2 / (t/2)^2 := by
  classical
  split_ifs with hq hcell hcell
  · positivity
  · positivity
  · have herr : t/2 ≤ dist (f.decode i (f.send x, fun j => x j) k) (x i k) := by
      by_contra! hr
      exact hq (format_quantized_reconstruction f hL hb hη ha hgain x hx i k hcell hr)
    rw [Real.dist_eq] at herr
    have herr2 : (t/2)^2 ≤ (f.decode i (f.send x, fun j => x j) k - x i k)^2 := by
      rw [← sq_abs (f.decode i (f.send x, fun j => x j) k - x i k)]
      exact pow_le_pow_left₀ (by positivity) herr _
    rw [zero_add, le_div_iff₀ (by positivity), one_mul]
    exact herr2
  · have hnonneg : 0 ≤ (f.decode i (f.send x, fun j => x j) k - x i k)^2 / (t/2)^2 := by positivity
    linarith

/-- A point without the prescribed margin is close to one of the grid boundaries. -/
theorem format_no_margin_boundary {c a t x : ℝ} (ha : 0 < a)
    (h : ¬ FormatCellMargin c a t x) :
    ∃ k : ℤ, |x - (c + a * k)| < t := by
  let k := formatShiftedIndex c a x
  have hl := (le_div_iff₀ ha).mp (Int.floor_le ((x-c)/a))
  have hu := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((x-c)/a))
  change (k : ℝ) * a ≤ x - c at hl
  change x - c < ((k : ℝ) + 1) * a at hu
  unfold FormatCellMargin at h
  change ¬ (c + a * k + t ≤ x ∧ x ≤ c + a * ((k : ℝ) + 1) - t) at h
  push Not at h
  by_cases hx : c + a * k + t ≤ x
  · refine ⟨k + 1, ?_⟩
    push_cast
    rw [abs_of_nonpos (by nlinarith)]
    linarith [h hx]
  · refine ⟨k, ?_⟩
    rw [abs_of_nonneg (by nlinarith)]
    push Not at hx
    linarith

theorem format_margin_measurable (c a t : ℝ) :
    MeasurableSet {x | FormatCellMargin c a t x} := by
  have hf : Measurable (formatShiftedIndex c a) := Int.measurable_floor.comp ((measurable_id.sub_const c).div_const a)
  have hcast : Measurable (fun x => ((formatShiftedIndex c a x : ℤ) : ℝ)) :=
    (measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf
  exact (measurableSet_le (by fun_prop : Measurable (fun x => c + a *
    (formatShiftedIndex c a x : ℝ) + t)) measurable_id).inter
      (measurableSet_le measurable_id (by fun_prop : Measurable (fun x => c + a *
        ((formatShiftedIndex c a x : ℝ) + 1) - t)))

/-- A finite averaging proof for the grid shift in §2.4. Choose q evenly
    spaced shifts. At most one of them places a given scalar within t of
    a boundary, including possible atoms on grid boundaries. -/
theorem format_shift_exists (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a t : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q) (ht : 2*t ≤ a/q) :
    ∃ j : Fin q, μ.real {x | ¬ FormatCellMargin (a * j.val / q) a t x} ≤ 1/q := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let E (j : Fin q) := {x | ¬ FormatCellMargin (a * j.val / q) a t x}
  have hm (j : Fin q) : MeasurableSet (E j) := (format_margin_measurable _ _ _).compl
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨k, hk⟩ := format_no_margin_boundary ha hi
    obtain ⟨l, hl⟩ := format_no_margin_boundary ha hj
    let z : ℤ := (i.val : ℤ) - j.val + q * (k-l)
    have hzne : z ≠ 0 := by
      intro hz
      have hi' : (i.val : ℤ) < q := by exact_mod_cast i.isLt
      have hj' : (j.val : ℤ) < q := by exact_mod_cast j.isLt
      by_cases hkl : k = l
      · subst l
        apply hij
        apply Fin.ext
        dsimp [z] at hz
        omega
      · have hh : 0 < |k-l| := abs_pos.mpr (sub_ne_zero.mpr hkl)
        have hm : 1 ≤ |k-l| := by omega
        have he : (q : ℤ) * (k-l) = (j.val : ℤ) - i.val := by dsimp [z] at hz; linarith
        have he' := congrArg abs he
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℤ))] at he'
        have h₁ : (q : ℤ) ≤ (q : ℤ) * |k-l| := by nlinarith
        have h₂ : |(j.val : ℤ) - i.val| < q := abs_lt.mpr ⟨by omega, by omega⟩
        omega
    have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by
      have hp : 0 < |z| := abs_pos.mpr hzne
      exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
    let w (i : Fin q) (k : ℤ) : ℝ := a * i.val / q + a*k
    have he : w i k - w j l = (a/q) * z := by
      dsimp [w, z]
      push_cast
      field_simp
      ring
    have hfar : a/q ≤ |w i k - w j l| := by
      rw [he, abs_mul, abs_of_pos (div_pos ha hq')]
      exact le_mul_of_one_le_right (by positivity) hz'
    have hnear : |w i k - w j l| < 2*t := by
      have heq : w i k - w j l = (x - w j l) - (x - w i k) := by ring
      rw [heq]
      change |x - w i k| < t at hk
      change |x - w j l| < t at hl
      exact (abs_sub _ _).trans_lt (by linarith)
    linarith
  have hsum : ∑ j, μ.real (E j) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdis hm]
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  by_contra! hn
  have hlt : ∑ _ : Fin q, (1 : ℝ)/q < ∑ j, μ.real (E j) := by
    apply Finset.sum_lt_sum (fun i _ => (hn i).le)
    exact ⟨⟨0, hq⟩, Finset.mem_univ _, hn ⟨0,hq⟩⟩
  have he : ∑ _ : Fin q, (1 : ℝ)/q = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hq'.ne']
  linarith

/-- Expected finite-resolution Hamming loss at each demanded coordinate,
    under the actual independent compact source law. -/
theorem format_hamming_expectation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {R η a c t : ℝ} {L : NNReal}
    (f : IndexCode S d b ℝ ℝ) (hfm : Measurable f.send)
    (hL : DecoderGains f L) (hb : EncoderBound f R)
    (hη : 0 < η) (ha : 0 < a) (ht : 0 < t) (hgain : (L : ℝ) * η ≤ t/2)
    (i : Fin s) (k : Fin d) :
    let ν := iidSource μ (fun _ : Fin s => d)
    let Miss := {x : Fin s → Block d | formatShiftedIndex c a (f.decode i
        (formatWireRead η R (formatWireLabel η R (f.send x)), fun j => x j) k) ≠
      formatShiftedIndex c a (x i k)}
    (∫⁻ x, Miss.indicator 1 x ∂ν) ≤
      μ {z | ¬ FormatCellMargin c a t z} + (ENNReal.ofReal ((t/2)^2))⁻¹ *
        ∫⁻ x, ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2) ∂ν := by
  classical
  intro ν Miss
  let B := {z | ¬ FormatCellMargin c a t z}
  let Bad : Set (Fin s → Block d) := (fun x => x i k) ⁻¹' B
  let loss (x : Fin s → Block d) :=
    ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2)
  let D := (ENNReal.ofReal ((t/2)^2))⁻¹
  have hBm : MeasurableSet B := (format_margin_measurable c a t).compl
  have hE : MeasurePreserving (fun x : Fin s → Block d => x i k) ν μ :=
    (measurePreserving_eval (fun _ : Fin d => μ) k).comp
      (measurePreserving_eval (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ)) i)
  have hBad : ∫⁻ x, Bad.indicator (1 : (Fin s → Block d) → ℝ≥0∞) x ∂ν = μ B := by
    rw [lintegral_indicator_one (hE.measurable hBm)]
    exact hE.measure_preimage hBm.nullMeasurableSet
  have hBadm : Measurable (Bad.indicator (1 : (Fin s → Block d) → ℝ≥0∞)) :=
    measurable_const.indicator (hE.measurable hBm)
  have hlm : Measurable loss := by
    have hDec : Measurable (fun x : Fin s → Block d => f.decode i (f.send x, fun j => x j)) :=
      (hL i).continuous.measurable.comp (hfm.prodMk
        (Measurable.of_eval fun j => measurable_pi_apply j.val))
    have he := ((measurable_pi_apply k).comp hDec).sub hE.measurable
    exact (he.pow_const 2).ennreal_ofReal
  have hsupp := ae_supported_iid (d := fun _ : Fin s => d) measurableSet_Icc hμ
  change (∫⁻ x, Miss.indicator 1 x ∂ν) ≤ μ B + D * ∫⁻ x, loss x ∂ν
  calc
    _ ≤ ∫⁻ x, Bad.indicator 1 x + D * loss x ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hsupp] with x hx
      have he := ENNReal.ofReal_le_ofReal
        (format_hamming_coordinate (c := c) f hL hb hη ha ht hgain x hx i k)
      have hnonneg : 0 ≤ (if FormatCellMargin c a t (x i k) then (0 : ℝ) else 1) := by
        split <;> norm_num
      rw [ENNReal.ofReal_add hnonneg (by positivity), ENNReal.ofReal_div_of_pos (by positivity)] at he
      rw [div_eq_mul_inv, mul_comm] at he
      by_cases hmiss : x ∈ Miss <;> by_cases hbad : x ∈ Bad <;>
        simp_all [Miss, Bad, B, D, loss, Set.indicator_of_mem, Set.indicator_of_notMem]
    _ = _ := by rw [lintegral_add_left hBadm, lintegral_const_mul _ hlm, hBad]

#print axioms Network.format_hamming_expectation
#print axioms Network.format_shift_exists
#print axioms Network.format_quantized_reconstruction
#print axioms Network.format_hamming_coordinate

end Network
