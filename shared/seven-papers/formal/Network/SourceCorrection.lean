import Network.SourceSubadditive

namespace Network.Source
open MeasureTheory Finset
open scoped ENNReal

theorem pooled_entropy {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (q : Fin d → Fin k → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (p : ℝ) (hs : ∑ i, ∑ j, q i j = d*p) :
    ∑ i, ∑ j, Real.negMulLog (q i j) ≤
      d * (Real.negMulLog p + p * Real.log k) := by
  let z (x : Fin d × Fin k) := q x.1 x.2
  have hz (x) (_ : x ∈ univ) : 0 ≤ z x := hq _ _
  have hsz : ∑ x, z x = d*p := by rw [Fintype.sum_prod_type]; exact hs
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_right (hsz ▸ sum_nonneg hz : 0 ≤ (d:ℝ)*p) hd'
  rw [← Fintype.sum_prod_type' (f := fun i j => Real.negMulLog (q i j))]
  change shannon z ≤ _
  rcases hp.eq_or_lt with he|hp
  · have h0 (x) : z x = 0 := le_antisymm
      ((single_le_sum hz (mem_univ x)).trans (by rw [hsz,← he,mul_zero])) (hz _ (mem_univ _))
    simp [shannon,h0,← he]
  let m := (d:ℝ)*p
  have hm : 0 < m := mul_pos hd' hp
  have h1 : ∑ x, z x / m = 1 := by rw [← sum_div,hsz]; exact div_self hm.ne'
  have hle := negMulLog_sum_le_log_card univ (fun x => z x / m)
    (fun i hi => div_nonneg (hz _ hi) hm.le) h1
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    Real.log_mul hd'.ne' hk'.ne'] at hle
  have hsum : shannon z = m * (∑ x, Real.negMulLog (z x / m)) + Real.negMulLog m := by
    calc
      _ = ∑ x, Real.negMulLog (m*(z x/m)) := sum_congr rfl fun _ _ => by
          rw [mul_div_cancel₀ _ hm.ne']
      _ = _ := by simp only [Real.negMulLog_mul,sum_add_distrib,← mul_sum,← sum_mul,h1,one_mul,
          add_comm]
  rw [hsum]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hle hm.le) _).trans_eq ?_
  simp only [m,Real.negMulLog_eq_neg,Real.log_mul hd'.ne' hp.ne']
  ring

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1-p)) / Real.log 2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ}

noncomputable def errorFraction (μ : Measure Ω) (e : Ω → Fin d → Fin (k+1)) :=
  (∑ i : Fin d, μ.real {x | e x i ≠ 0}) / d

theorem correction_entropy (hd : 0 < d) (hk : 0 < k)
    {e : Ω → Fin d → Fin (k+1)} (he : Measurable e) :
    let p := errorFraction μ e
    0 ≤ p ∧ p ≤ 1 ∧ entropy μ e ≤ d * (binaryEntropy p * Real.log 2 + p * Real.log k) := by
  let p := errorFraction μ e
  let m (i : Fin d) := atomMass μ (fun x => e x i)
  have hm (i : Fin d) : ∑ j, m i j = 1 := atomMass_sum μ ((measurable_pi_apply i).comp he)
  have hz (i : Fin d) : m i 0 + μ.real {x | e x i ≠ 0} = 1 := by
    have h := ((measurable_pi_apply i).comp he) (measurableSet_singleton (0:Fin (k+1)))
    change μ.real ((fun x => e x i) ⁻¹' {0}) + μ.real ((fun x => e x i) ⁻¹' {0})ᶜ = 1
    exact (measureReal_add_measureReal_compl h).trans probReal_univ
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : ∑ i, μ.real {x | e x i ≠ 0} = d*p := (mul_div_cancel₀ _ hd'.ne').symm
  have hz' : ∑ i, m i 0 = d*(1-p) := by
    have hs := sum_congr (s₁ := univ) rfl (fun i _ => hz i)
    rw [sum_add_distrib,hsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    linarith
  have hu : ∑ i, ∑ j : Fin k, m i j.succ = d*p := by
    rw [← hsum]
    apply sum_congr rfl
    intro i _
    have h := hm i
    rw [Fin.sum_univ_succ] at h
    linarith [hz i]
  have h0 := pooled_entropy hd (k := 1) (by decide) (fun i _ => m i 0)
    (fun i _ => atomMass_nonneg _ _ _) (1-p) (by simpa using hz')
  have h1 := pooled_entropy hd hk (fun i j => m i j.succ) (fun _ _ => atomMass_nonneg _ _ _) p hu
  simp at h0
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨div_nonneg (sum_nonneg fun i _ => measureReal_nonneg) hd'.le,?_,?_⟩
  · have hh : 0 ≤ (d:ℝ)*(1-p) := hz' ▸ sum_nonneg (fun i _ => atomMass_nonneg _ _ _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hd')
  · refine (entropy_vector he).trans ?_
    change ∑ i, ∑ j, Real.negMulLog (m i j) ≤
      (d:ℝ) * (binaryEntropy p * Real.log 2 + p * Real.log k)
    simp only [Fin.sum_univ_succ (n := k),sum_add_distrib,binaryEntropy,
      div_mul_cancel₀ _ h2.ne']
    linarith

#print axioms Network.Source.correction_entropy
end Network.Source
