import Network.OuterPacking
import Network.OuterProduct
import Network.WindowTables

namespace Network

open Finset MeasureTheory
open scoped ENNReal

variable {a b d t : ℕ}

theorem wordMass_factor (p : Fin a → ℝ) (hp : ∀ x, 0 ≤ p x)
    (P : Fin a → Fin b) (x : Fin d → Fin a) :
    wordMass p x = wordMass (marginalMass p P) (P ∘ x) * wordMass (childProb p P) x := by
  unfold wordMass
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (childProb_mass p P hp (x i)).symm

theorem high_information_fiber (p : Fin a → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (P : Fin a → Fin b) (S : Finset (Fin d → Fin a)) (hmass : 1/4 ≤ ∑ x ∈ S, wordMass p x)
    {h : ℝ} (hinfo : ∀ x ∈ S, 0 < wordMass p x ∧ d*(h-1) ≤ ∑ k, childInfo p P (x k))
    (hd : 0 < d) (ht : t * Real.log 2 ≤ d*(h-7)) :
    ∃ y : Fin d → Fin b, (2 : ℝ)^t * Real.exp (2*d) ≤
      ((S.filter (fun x => P ∘ x = y)).card : ℝ) := by
  classical
  let B := (2 : ℝ)^t * Real.exp (2*d)
  let C := Real.exp (-(d*(h-1)))
  have hBC : B*C < 1/4 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog : (2 : ℝ)^t = Real.exp (t * Real.log 2) := by
      rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    dsimp only [B,C]
    rw [hlog, ← Real.exp_add, ← Real.exp_add]
    let z := (t : ℝ) * Real.log 2 + 2*d + -(d*(h-1))
    have hz : z ≤ -4 := by dsimp [z]; linarith
    have h4 : 4 < Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos z)] at h4
    change Real.exp z < 1/4
    linarith
  by_contra! hn
  let q := marginalMass p P
  have hsum : ∑ y : Fin d → Fin b, wordMass q y = 1 :=
    wordMass_sum q ((marginalMass_sum p P).trans hs) _
  apply (not_lt_of_ge hmass)
  rw [← sum_fiberwise S (fun x => P ∘ x)]
  calc
    _ ≤ ∑ y : Fin d → Fin b, (B*C) * wordMass q y := by
      apply sum_le_sum
      intro y _
      have hy := wordMass_nonneg q (marginalMass_nonneg p P hp) y
      let U := S.filter fun x => P ∘ x = y
      calc
        _ ≤ ∑ _ ∈ U, C * wordMass q y := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hx',hxy⟩ := mem_filter.mp hx
          obtain ⟨hx₀,hx₁⟩ := hinfo x hx'
          have hpos : 0 < wordMass (childProb p P) x := by
            rw [wordMass_factor p hp P x] at hx₀
            exact pos_of_mul_pos_right hx₀ (wordMass_nonneg q (marginalMass_nonneg p P hp) _)
          have hsmall : wordMass (childProb p P) x ≤ C := by
            rw [← Real.log_le_iff_le_exp hpos,
              conditional_word_log p P hp hx₀]
            exact neg_le_neg hx₁
          rw [wordMass_factor p hp P x, hxy, mul_comm]
          exact mul_le_mul_of_nonneg_right hsmall hy
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_assoc]
          exact mul_le_mul_of_nonneg_right (hn y).le (mul_nonneg (Real.exp_pos _).le hy)
    _ < _ := by rw [← mul_sum,hsum,mul_one]; exact hBC

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}

theorem many_good_words (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    {L : ℝ → Fin a} (hL : Measurable L) (P : Fin a → Fin b)
    {M : ℕ} (hc : ∀ y, (fiberFinset P y).card ≤ M) (hd : 0 < d) (hd' : 16*M ≤ d)
    (g : Block d → ℝ≥0∞) (hg : Measurable g) :
    let ν := Measure.pi (fun _ : Fin d => μ)
    let p := atomMass μ L
    let h := shannon p - shannon (marginalMass p P)
    ∃ S : Finset (Fin d → Fin a), 1/4 ≤ ∑ x ∈ S, wordMass p x ∧
      (∀ x ∈ S, 0 < wordMass p x ∧ d*(h-1) ≤ ∑ k, childInfo p P (x k)) ∧
      ∀ x ∈ S, ∃ z : Block d, (∀ k, z k ∈ K) ∧
        g z ≤ 2 * (∫⁻ y, g y ∂ν) ∧ wordLabel L z = x := by
  classical
  intro ν p h
  let rare := univ.filter (fun x : Fin d → Fin a =>
    ¬ (0 < wordMass p x ∧ d*(h-1) ≤ ∑ k, childInfo p P (x k)))
  let S := univ.filter (fun x : Fin d → Fin a => x ∉ rare ∧ ∃ z : Block d,
    (∀ k, z k ∈ K) ∧ g z ≤ 2 * (∫⁻ y, g y ∂ν) ∧ wordLabel L z = x)
  refine ⟨S,?_,fun x hx => not_not.mp fun h' => (mem_filter.mp hx).2.1
    (mem_filter.mpr ⟨mem_univ _,h'⟩),fun _ hx => (mem_filter.mp hx).2.2⟩
  have hrare : ν.real (wordLabel L ⁻¹' (↑rare : Set (Fin d → Fin a))) ≤ 1/4 := by
    rw [wordLabel_preimage μ hL]
    refine (childInfo_tail p P (atomMass_nonneg _ _) (atomMass_sum μ hL) hc hd
      (δ := 1) zero_lt_one rfl rare ?_).trans ?_
    · intro x hx hx'
      have hlt : (∑ k, childInfo p P (x k)) < d*(h-1) :=
        lt_of_not_ge fun hn => (mem_filter.mp hx).2 ⟨hx',hn⟩
      unfold h at hlt
      exact le_trans (by linarith) (neg_le_abs _)
    · have hd₀ := Nat.cast_pos (α := ℝ) |>.mpr hd
      rw [div_le_iff₀ (by positivity)]
      have : 16*(M : ℝ) ≤ d := by exact_mod_cast hd'
      linarith
  let low := {z | g z ≤ 2 * (∫⁻ y, g y ∂ν)}
  let A := Set.pi Set.univ (fun _ : Fin d => K)
  have ha : A ∈ ae ν := by
    rw [mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun _ => hK)]
    simp [ν, Measure.pi_pi, (prob_compl_eq_zero_iff hK).mp hμ]
  have hlo : 1/2 ≤ ν.real (low ∩ A) := by
    have he : low ∩ A =ᵐ[ν] low := by
      filter_upwards [ha] with x hx
      simp [hx]
    rw [measureReal_congr he]
    exact large_low_cost ν g hg
  have hsub : low ∩ A ⊆ wordLabel L ⁻¹' (↑rare : Set (Fin d → Fin a)) ∪
      wordLabel L ⁻¹' (↑S : Set (Fin d → Fin a)) := by
    intro z hz
    by_cases hh : wordLabel L z ∈ rare
    · exact Or.inl hh
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,hh,z,fun k => hz.2 k (Set.mem_univ _),hz.1,rfl⟩)
  have hle := (hlo.trans (measureReal_mono hsub (measure_ne_top ν _))).trans (measureReal_union_le _ _)
  rw [wordLabel_preimage μ hL S] at hle
  unfold p
  linarith

#print axioms Network.high_information_fiber
#print axioms Network.many_good_words

end Network
