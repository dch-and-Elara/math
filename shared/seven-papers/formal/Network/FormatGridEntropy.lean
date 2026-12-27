import Network.FormatRadix
import Network.FormatRMS

namespace Network

open Set Finset MeasureTheory Filter
open scoped ENNReal

/-- Entropy of one finite label changes by at most a log-cardinality
    overhead when each realized fiber has only that many joint labels. -/
theorem format_entropy_compare_finite {Ω : Type*} {A B : Type u} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → A) (y : Ω → B) {K : Set Ω} (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    (hx : Measurable x) (hy : Measurable y)
    (J : Finset (A × B)) (hJ : ∀ z ∈ K, (x z, y z) ∈ J)
    {M : ℕ} (hM : 0 < M)
    (hF : ∀ b, (fiberFinset (fun j : J => j.val.2) b).card ≤ M) :
    shannonBits (atomMass μ x) ≤ shannonBits (atomMass μ y) + Real.logb 2 M := by
  classical
  have hne : K.Nonempty := by
    have h := (prob_compl_eq_zero_iff hK).mp hμ
    contrapose! h
    simp [h]
  obtain ⟨z₀, hz₀⟩ := hne
  let j₀ : J := ⟨(x z₀, y z₀), hJ z₀ hz₀⟩
  let f (p : A × B) : J := if hp : p ∈ J then ⟨p,hp⟩ else j₀
  let L (z : Ω) : J := f (x z, y z)
  have hLm : Measurable L := (measurable_of_finite f).comp (hx.prodMk hy)
  let p := atomMass μ L
  have hproj (Z : Type u) [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
      (π : J → Z) (u : Ω → Z) (he : ∀ z ∈ K, π (L z) = u z) :
      marginalMass p π = atomMass μ u := by
    funext i
    rw [marginalMass]
    simp only [p, atomMass, ← ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)]
    rw [sum_measure_preimage_singleton _ (fun j _ => hLm (measurableSet_singleton j))]
    congr 1
    apply measure_congr
    filter_upwards [ae_iff.mpr hμ] with z hz
    change L z ∈ fiberFinset π i ↔ u z = i
    rw [mem_fiberFinset, he z hz]
  have h1 := hproj A (fun j => j.val.1) x (fun z hz => by simp [L, f, hJ z hz])
  have h2 := hproj B (fun j => j.val.2) y (fun z hz => by simp [L, f, hJ z hz])
  have hLx := shannon_chain_rule p (fun j : J => j.val.1) (atomMass_nonneg _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hleft : shannonBits (atomMass μ x) ≤ shannonBits p := by
    unfold shannonBits
    apply div_le_div_of_nonneg_right _ hlog.le
    rw [hLx, h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (atomMass_nonneg μ x i)
        (fiberEntropy_bounds p (fun j : J => j.val.1) (atomMass_nonneg _ _) (J.card+1)
          (by omega) (fun i => (Finset.card_le_card (Finset.subset_univ _)).trans
            (by simp)) i).1)
  have hright := (shannonBits_branch_bound p (fun j : J => j.val.2)
    (atomMass_nonneg _ _) (atomMass_sum μ hLm) M hM hF).2
  rw [h2] at hright
  linarith

/-- A finite alphabet for shifted grid labels, keeping every label actually
    attained on the compact interval and assigning a default outside it. -/
noncomputable def formatFiniteShift (N : ℕ) (c a x : ℝ) : Fin (2*N+1) :=
  gridLabel N c a x

theorem formatFiniteShift_measurable (N : ℕ) (c a : ℝ) :
    Measurable (formatFiniteShift N c a) := by
  let f (j : ℤ) : Fin (2*N+1) :=
    if h : 0 ≤ j + N ∧ (j + N).toNat < 2*N+1 then ⟨(j+N).toNat,h.2⟩ else 0
  have h : Measurable (formatShiftedIndex c a) :=
    Int.measurable_floor.comp ((measurable_id.sub_const c).div_const a)
  exact (measurable_of_countable f).comp h

theorem formatFiniteShift_of_eq (N : ℕ) {c a x y : ℝ}
    (h : formatShiftedIndex c a x = formatShiftedIndex c a y) :
    formatFiniteShift N c a x = formatFiniteShift N c a y := by
  let f (j : ℤ) : Fin (2*N+1) :=
    if h : 0 ≤ j + N ∧ (j + N).toNat < 2*N+1 then ⟨(j+N).toNat,h.2⟩ else 0
  exact congrArg f h

theorem formatFiniteShift_injective_label (N : ℕ) {c a x y : ℝ} (ha : 0 < a)
    (hx : dist x c ≤ a*N) (hy : dist y c ≤ a*N)
    (h : formatFiniteShift N c a x = formatFiniteShift N c a y) :
    formatShiftedIndex c a x = formatShiftedIndex c a y := by
  have he := congrArg (gridValue c a) h
  change gridValue c a (gridLabel N c a x) = gridValue c a (gridLabel N c a y) at he
  rw [gridLabel_value _ _ _ ha hx, gridLabel_value _ _ _ ha hy] at he
  unfold gridRound at he
  exact_mod_cast (mul_left_cancel₀ ha.ne' (add_left_cancel he))

theorem format_equal_interval_width {c a x y : ℝ} (ha : 0 < a)
    (h : formatShiftedIndex c a x = formatShiftedIndex c a y) :
    dist x y < a := by
  have hlx := (le_div_iff₀ ha).mp (Int.floor_le ((x-c)/a))
  have hux := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((x-c)/a))
  have hly := (le_div_iff₀ ha).mp (Int.floor_le ((y-c)/a))
  have huy := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((y-c)/a))
  unfold formatShiftedIndex at h
  rw [h] at hlx hux
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

private theorem format_shifted_label_close (n : ℕ) {c x y : ℝ}
    (hc : c ∈ Set.Icc 0 ((2 : ℝ)^n)⁻¹) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hxy : formatFiniteShift (2^n) c ((2 : ℝ)^n)⁻¹ x =
      formatFiniteShift (2^n) c ((2 : ℝ)^n)⁻¹ y) :
    prefixIndex 2 n x ≤ prefixIndex 2 n y + 1 := by
  have hN : 0 < (2 : ℝ)^n := by positivity
  have hN₁ : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hc' : c ≤ 1 := hc.2.trans (inv_le_one_of_one_le₀ hN₁)
  have hr (z : ℝ) (hz : z ∈ Set.Icc 0 1) : dist z c ≤ ((2 : ℝ)^n)⁻¹ * ((2^n : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ hN.ne', Real.dist_eq, abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2, hc.1]⟩
  have hdist := format_equal_interval_width (inv_pos.mpr hN)
    (formatFiniteShift_injective_label (2^n) (inv_pos.mpr hN) (hr x hx) (hr y hy) hxy)
  have hprex := (prefixIndex_bounds (by decide : 0 < 2) n hx).1
  have hprey := (prefixIndex_bounds (by decide : 0 < 2) n hy).2
  have hlt : (2 : ℝ)^n*(x-y) < 1 := by
    rw [Real.dist_eq] at hdist
    have hd := (le_abs_self (x-y)).trans_lt hdist
    have hh := mul_lt_mul_of_pos_left hd hN
    rwa [mul_inv_cancel₀ hN.ne'] at hh
  have he : (prefixIndex 2 n x : ℝ) < prefixIndex 2 n y + 2 := by
    push_cast at hprex hprey
    nlinarith [hlt]
  have hi : prefixIndex 2 n x < prefixIndex 2 n y + 2 := by exact_mod_cast he
  omega

/-- A shifted cell at dyadic resolution meets at most two original
    prefix cells. The selective entropy loss is at most one bit. -/
theorem format_shifted_entropy_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc 0 ((2 : ℝ)^n)⁻¹) :
    formatPrefixEntropy μ 2 n ≤
      shannonBits (atomMass μ (formatFiniteShift (2^n) c ((2 : ℝ)^n)⁻¹)) + 1 := by
  classical
  let P := formatPrefix 2 n
  let Q := formatFiniteShift (2^n) c ((2 : ℝ)^n)⁻¹
  let J : Finset (Fin (2^n) × Fin (2*2^n+1)) :=
    Finset.univ.filter fun p => ∃ x ∈ Set.Icc (0 : ℝ) 1, p = (P x,Q x)
  have hJ (x : ℝ) (hx : x ∈ Set.Icc 0 1) : (P x,Q x) ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hf (b : Fin (2*2^n+1)) : (fiberFinset (fun j : J => j.val.2) b).card ≤ 2 := by
    let T := fiberFinset (fun j : J => j.val.2) b
    by_cases hT : T.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image T (fun p => p.val.1.val) hT
      let A : Finset ℕ := {u.val.1.val, u.val.1.val+1}
      have hmap : Set.MapsTo (fun p : J => p.val.1.val) (↑T : Set J) A := by
        intro v hv
        have hle := hmin v hv
        obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp v.property).2
        obtain ⟨y, hy, ye⟩ := (Finset.mem_filter.mp u.property).2
        have hxy : Q x = Q y :=
          (congrArg Prod.snd he).symm.trans (((mem_fiberFinset _ _ _).mp hv).trans
            (((mem_fiberFinset _ _ _).mp hu).symm.trans (congrArg Prod.snd ye)))
        have hh := format_shifted_label_close n hc hx hy hxy
        have hvx := congrArg (fun p : Fin (2^n) × Fin (2*2^n+1) => p.1.val) he
        have huy := congrArg (fun p : Fin (2^n) × Fin (2*2^n+1) => p.1.val) ye
        change v.val.1.val = prefixIndex 2 n x at hvx
        change u.val.1.val = prefixIndex 2 n y at huy
        change v.val.1.val ∈ A
        simp only [A, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hinj : Set.InjOn (fun p : J => p.val.1.val) (↑T : Set J) := by
        intro u hu v hv he
        apply Subtype.ext
        exact Prod.ext (Fin.ext he) (((mem_fiberFinset _ _ _).mp hu).trans
          ((mem_fiberFinset _ _ _).mp hv).symm)
      exact (Finset.card_le_card_of_injOn _ hmap hinj).trans (by simp [A])
    · change T.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
      decide
  have h := format_entropy_compare_finite μ P Q measurableSet_Icc hμ
    (formatPrefix_measurable 2 n) (formatFiniteShift_measurable _ _ _) J hJ (M := 2) (by decide) hf
  simpa only [formatPrefixEntropy, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    using h

#print axioms Network.format_shifted_entropy_lower
#print axioms Network.format_entropy_compare_finite
#print axioms Network.formatFiniteShift_injective_label

end Network
