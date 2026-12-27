import Network.FormatOuterPacking

namespace Network

open Set Finset MeasureTheory
open scoped ENNReal

variable {a d t : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Each outer message has a representative in the actual raw support.
    All representatives in the chosen book have controlled conditional cost. -/
theorem format_choose_outer_book {K : Set ℝ} (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    (Q : ℝ → Fin a) (hQ : Measurable Q) (hd : 0 < d) (hD : 16*a ≤ d)
    {r : ℝ} (hr : 0 ≤ r)
    (ht : t*Real.log 2 ≤ d*(shannon (atomMass μ Q)-6-r*Real.log ((a : ℝ)+1)))
    (g : Block d → ℝ≥0∞) (hg : Measurable g) :
    ∃ e : Digits 2 t → Block d,
      (∀ u k, e u k ∈ K) ∧
      (∀ u v, u ≠ v → r*d < misses (wordLabel Q (e u)) (wordLabel Q (e v))) ∧
      ∀ u, g (e u) ≤ 2*∫⁻ z, g z ∂Measure.pi (fun _ : Fin d => μ) := by
  classical
  let p := atomMass μ Q
  let P : Fin a → Fin 1 := fun _ => 0
  have hbranch (i : Fin 1) : (fiberFinset P i).card ≤ a :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hp0 : ∀ i, 0 ≤ p i := atomMass_nonneg _ _
  have hP (i : Fin 1) : marginalMass p P i = 1 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change marginalMass p P 0 = 1
    rw [marginalMass]
    have he : fiberFinset P (0 : Fin 1) = Finset.univ := by ext j; simp [P]
    rw [he]
    exact atomMass_sum μ hQ
  have hz : shannon (marginalMass p P) = 0 := by
    unfold shannon
    simp only [hP, Real.negMulLog_one, Finset.sum_const_zero]
  obtain ⟨A, hmass, hinfo, hrep⟩ := many_good_words hK hμ hQ P hbranch hd hD g hg
  have hpow : (2 : ℝ)^t = Real.exp (t*Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  let Z := Real.exp (-(d*(shannon p-1)))
  have hword (w : Fin d → Fin a) (hw : w ∈ A) : wordMass p w ≤ Z := by
    obtain ⟨hm, hi⟩ := hinfo w hw
    have hmass_eq : wordMass p w = wordMass (childProb p P) w := by
      rw [wordMass_factor p hp0 P w]
      have hp' : wordMass (marginalMass p P) (P ∘ w) = 1 := by simp [wordMass, hP]
      rw [hp', one_mul]
    have hi' : d * (shannon p - 1) ≤ ∑ i, childInfo p P (w i) := by
      change d*(shannon p - shannon (marginalMass p P)-1) ≤ _ at hi
      simpa only [hz, sub_zero] using hi
    change wordMass p w ≤ Real.exp (-(d*(shannon p-1)))
    have hlog : Real.log (wordMass p w) = -∑ i, childInfo p P (w i) := by
      rw [← conditional_word_log p P hp0 hm, hmass_eq]
    exact (Real.log_le_iff_le_exp hm).mp (hlog.trans_le (neg_le_neg hi'))
  have hcard : (1/4 : ℝ) ≤ (A.card : ℝ)*Z :=
    hmass.trans ((Finset.sum_le_sum hword).trans_eq (by rw [sum_const, nsmul_eq_mul]))
  have hcost : ((2 : ℝ)^t * Real.exp (d*(1+r*Real.log ((a : ℝ)+1))))*Z < 1/4 := by
    rw [hpow, ← Real.exp_add]
    dsimp only [Z]
    rw [← Real.exp_add]
    let z := (t : ℝ)*Real.log 2 + d*(1+r*Real.log ((a : ℝ)+1)) + -(d*(shannon p-1))
    change Real.exp z < 1/4
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hz' : z ≤ -4 := by dsimp [z, p]; linarith
    have h4 : 4 < Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos z)] at h4
    linarith
  have he : (2 : ℝ)^t * Real.exp (d*(1+r*Real.log ((a : ℝ)+1))) ≤ A.card :=
    le_of_mul_le_mul_right (hcost.le.trans hcard) (Real.exp_pos _)
  obtain ⟨u, uh, udis⟩ := format_pack_words A r hr he
  choose e heK heCost heQ using fun y => hrep (u y) (uh y)
  refine ⟨e, heK, ?_, heCost⟩
  intro x y hxy
  rw [heQ x, heQ y]
  exact udis x y hxy

#print axioms Network.format_choose_outer_book

end Network
