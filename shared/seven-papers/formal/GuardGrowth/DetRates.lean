import GuardGrowth.DetLift
import GuardGrowth.Capacity

namespace Width.GuardGrowth.Det

open Filter Set
open scoped Topology Classical

variable {A S : Type*} [Fintype A] [Fintype S] {r : A → A → Prop}
  (s : S) (a : A) (hr : ∀ a, r a a)

noncomputable def lower (r : A → A → Prop) (s : S) (a : A) (n : ℕ) :=
  (maxProduct r s a n : ℝ) ^ ((n + 2 * Fintype.card (Node r s) : ℕ) : ℝ)⁻¹

include hr

theorem squeeze {n : ℕ} (hn : 0 < n) :
    lower r s a n ≤ upperRate (maxCode r s) ∧
    upperRate (maxCode r s) ≤ nthRoot (maxProduct r s a) n :=
  growth_squeeze _ _ (maxCode_zero s a hr) (maxCode_supermul s a hr)
    (maxProduct_submul r s a) (code_le_product s a hr) (maxCode_pos s a hr)
    (fun _ hn => padding s a hr hn) hn

theorem jsr :
    let R := upperRate (maxCode r s)
    Tendsto (nthRoot (maxCode r s)) atTop (𝓝 R) ∧
    Tendsto (nthRoot (maxProduct r s a)) atTop (𝓝 R) ∧
    IsLUB (nthRoot (maxCode r s) '' Ici 1) R ∧
    IsGLB (nthRoot (maxProduct r s a) '' Ici 1) R := by
  have hA := tendsto_code_root _ _ (maxCode_zero s a hr) (maxCode_supermul s a hr)
    (maxProduct_submul r s a) (code_le_product s a hr) (maxCode_pos s a hr)
  have hB := tendsto_product_root _ _ (maxCode_zero s a hr) (maxCode_supermul s a hr)
    (maxProduct_submul r s a) (code_le_product s a hr) (maxCode_pos s a hr)
    (fun _ hn => padding s a hr hn)
  refine ⟨hA,hB,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨n,hn,rfl⟩
    exact root_le_upperRate _ _ (maxCode_zero s a hr) (maxCode_supermul s a hr)
      (maxProduct_submul r s a) (code_le_product s a hr) hn
  · intro x hx
    exact le_of_tendsto hA ((eventually_ge_atTop 1).mono (fun _ hn =>
      hx (mem_image_of_mem _ hn)))
  · rintro _ ⟨n,hn,rfl⟩
    exact (squeeze s a hr hn).2
  · intro x hx
    exact ge_of_tendsto hB ((eventually_ge_atTop 1).mono (fun _ hn =>
      hx (mem_image_of_mem _ hn)))

/-- Quantitative gap for the two deterministic bounds, with log |A|. -/
theorem log_gap_le {n : ℕ} (hn : 0 < n) :
    let D := Fintype.card (Node r s)
    let M := Fintype.card S
    Real.log (nthRoot (maxProduct r s a) n) - Real.log (lower r s a n) ≤
      ((2*D : ℕ) : ℝ) * (n * Real.log (Fintype.card A) + Real.log M) /
        ((n : ℝ)*(n + ((2*D : ℕ) : ℝ))) := by
  dsimp only [lower,nthRoot]
  apply log_gap hn
  · exact_mod_cast (maxCode_pos s a hr n).trans_le (code_le_product s a hr n)
  · exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty S from ⟨s⟩)
  · exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩)
  · exact_mod_cast maxProduct_le r s a hn

include a in
theorem one_le_rate : 1 ≤ upperRate (maxCode r s) := by
  have h := (jsr s a hr).2.2.1.1 (mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp))
  have hp : 1 ≤ (maxCode r s 1 : ℝ) := by exact_mod_cast maxCode_pos s a hr 1
  exact hp.trans (by simpa [nthRoot] using h)

/-- The lower endpoint itself converges to the same rate. -/
theorem lower_tendsto : Tendsto (lower r s a) atTop (𝓝 (upperRate (maxCode r s))) := by
  let D := 2 * Fintype.card (Node r s)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have he : Tendsto (fun n : ℕ => (1 + (D : ℝ) * (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (ht.const_mul (D : ℝ))
    simpa using h.inv₀ (by simp)
  have hpos := zero_lt_one.trans_le (one_le_rate s a hr)
  have hh := (jsr s a hr).2.1.rpow he (Or.inl hpos.ne')
  rw [Real.rpow_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have heq : (n : ℝ)⁻¹ * (1 + (D : ℝ) * (n : ℝ)⁻¹)⁻¹ = ((n+D : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hn'.ne',mul_one,Nat.cast_add]
  rw [nthRoot,← Real.rpow_mul (Nat.cast_nonneg _),heq]
  rfl

theorem log_gap_tendsto :
    Tendsto (fun n => Real.log (nthRoot (maxProduct r s a) n) - Real.log (lower r s a n))
      atTop (𝓝 0) := by
  have hpos := zero_lt_one.trans_le (one_le_rate s a hr)
  simpa using ((jsr s a hr).2.1.log hpos.ne').sub ((lower_tendsto s a hr).log hpos.ne')

include a in
theorem rate_le_unambiguous : upperRate (maxCode r s) ≤ upperRate (codeMax r s) := by
  apply le_of_tendsto_of_tendsto (jsr s a hr).1 (accepted_growth_eq_bounded_width_rate r s a hr)
  exact Eventually.of_forall fun n => by
    obtain ⟨E,ht,C,_,he⟩ := maxCode_mem s a hr n
    have hle : maxCode r s n ≤ codeMax r s n := le_codeMax r s a n hr ⟨E,ht,C,he⟩
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle)
      (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For each tolerance all sufficiently long finite computations enclose
the deterministic rate, with the prescribed logarithmic precision. -/
theorem approximation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lower r s a n ≤ upperRate (maxCode r s) ∧
      upperRate (maxCode r s) ≤ nthRoot (maxProduct r s a) n ∧
      Real.log (nthRoot (maxProduct r s a) n) - Real.log (lower r s a n) < ε := by
  filter_upwards [eventually_gt_atTop 0,(log_gap_tendsto s a hr).eventually_lt_const hε]
    with n hn he
  exact ⟨(squeeze s a hr hn).1,(squeeze s a hr hn).2,he⟩

noncomputable def detRate (r : A → A → Prop) (k : ℕ) :=
  upperRate (maxCode r (0 : Fin (k+1)))

include a in
theorem sup_det_eq_capacity : sSup (range (detRate r)) = sSup (ordinaryRates r) := by
  have hb : BddAbove (ordinaryRates r) := by
    refine ⟨(Fintype.card A : ℝ),?_⟩
    rintro _ ⟨n,hn,L,_,_,_,rfl⟩
    have h := Fintype.card_le_of_injective (fun w : LanguageWord n L => w.val) Subtype.val_injective
    rw [Fintype.card_fun,Fintype.card_fin] at h
    apply le_trans (b := ((Fintype.card A : ℝ)^n) ^ (n : ℝ)⁻¹)
    · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hn.ne').le
  have hu (k : ℕ) : detRate r k ≤ sSup (ordinaryRates r) := by
    apply (rate_le_unambiguous (0 : Fin (k+1)) a hr).trans
    apply csSup_le (s := nthRoot (codeMax r (0 : Fin (k+1))) '' Ici (1 : ℕ))
      ⟨_,mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp)⟩
    rintro _ ⟨m,hm,rfl⟩
    exact le_csSup hb (width_block_mem a hr _ hm)
  have hupper : sSup (ordinaryRates r) ∈ upperBounds (range (detRate r)) := by
    rintro _ ⟨k,rfl⟩
    exact hu k
  refine le_antisymm (csSup_le (range_nonempty _) (fun _ h => hupper h)) ?_
  apply csSup_le ⟨_,width_block_mem a hr () (n := 1) (by decide)⟩
  rintro _ ⟨m,hm,L,hL,hI,hn,rfl⟩
  let k := Fintype.card (ResidualState A m)
  let z := (0 : Fin (k+1))
  have hd : Deterministic (residualEdges A m) m :=
    fun _ _ _ _ _ _ hv hw => hv.trans hw.symm
  have : Nonempty (AcceptedWord (residualEdges A m) m (residualStart L hL) (residualFinish A m)) :=
    Fintype.card_pos_iff.mp (by rw [acceptedWord_residual_card hL]; exact Fintype.card_pos_iff.mpr hn)
  have hmem := score_of_width z (residual_code hL hI) hr hd (fun i _ => by
    rw [Fintype.card_fin]
    exact (Fintype.card_le_of_injective (fun u : CutState (residualEdges A m) m
      (residualStart L hL) (residualFinish A m) i => u.val) Subtype.val_injective).trans
      (Nat.le_succ k))
  rw [← acceptedWord_residual_card hL]
  apply le_trans _ (le_csSup ⟨_,hupper⟩ (mem_range_self k))
  apply le_trans _ ((jsr z a hr).2.2.1.1 (mem_image_of_mem _ (show m ∈ Ici 1 from hm)))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_maxCode hmem)
    (inv_nonneg.mpr (Nat.cast_nonneg m))

#print axioms approximation
#print axioms sup_det_eq_capacity
#print axioms squeeze
#print axioms jsr
#print axioms log_gap_le
#print axioms lower_tendsto
#print axioms log_gap_tendsto
#print axioms rate_le_unambiguous

end Width.GuardGrowth.Det