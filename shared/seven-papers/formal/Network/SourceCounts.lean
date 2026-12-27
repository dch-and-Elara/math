import Network.SourceIndex
import Network.SourceFano
import Network.ChunkError

namespace Network.Source
open Finset MeasureTheory

variable {s n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ → Fin 2} {δ : ℝ}

def slots (w : Fin n → Fin 2) (i : Fin 2) := univ.filter fun j => w j = i

def overflow (μ : Measure ℝ) (L : ℝ → Fin 2) (δ : ℝ) (n : ℕ) (i : Fin 2) : Set (Block n) :=
  {x | (n : ℝ) * (atomMass μ L i + δ) < ((slots (wordLabel L x) i).card : ℝ)}

omit [IsProbabilityMeasure μ] in
theorem overflow_measurable (hL : Measurable L) (i : Fin 2) :
    MeasurableSet (overflow μ L δ n i) :=
  measurable_wordLabel hL (Set.toFinite
    {w | (n : ℝ) * (atomMass μ L i + δ) < ((slots w i).card : ℝ)}).measurableSet

theorem overflow_bound (hL : Measurable L) (hn : 0 < n) (hδ : 0 < δ) (i : Fin 2) :
    (scalarBlock μ n).real (overflow μ L δ n i) ≤ 1 / (n * δ^2) := by
  let p := atomMass μ L
  let f (a : Fin 2) := if a = i then (1:ℝ) else 0
  let g (a : Fin 2) := f a - p i
  have hp := atomMass_nonneg μ L
  have hs : ∑ a, p a = 1 := atomMass_sum μ hL
  have hf : ∑ a, p a * f a = p i := by simp [f]
  have hg : ∑ a, p a * g a = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hs, hf, one_mul, sub_self]
  have hm : ∑ a, p a * g a ^ 2 ≤ 1 := by
    apply le_trans (centered_second_bound p f hs hf)
    simpa [f] using (show p i ≤ 1 from
      (single_le_sum (f := p) (fun a _ => hp a) (mem_univ i)).trans_eq hs)
  let B := univ.filter fun w : Fin n → Fin 2 => (n : ℝ) * (p i + δ) < (slots w i).card
  have he : overflow μ L δ n i = wordLabel L ⁻¹' (↑B : Set (Fin n → Fin 2)) := by
    ext; simp [overflow,B,p]
  rw [he,scalarBlock,wordLabel_preimage μ hL]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (∑ x ∈ B, wordMass p x) * (n * δ)^2 ≤ n * (1 : ℝ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x ∈ B, wordMass p x * (∑ k, g (x k))^2 := by
        apply sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (wordMass_nonneg p hp x)
        apply pow_le_pow_left₀ (mul_pos hn' hδ).le
        have h := (mem_filter.mp hx).2
        have hc : ∑ k, f (x k) = ((slots x i).card : ℝ) := by
          simp [f,slots]
        simp only [g,sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith
      _ ≤ ∑ x : Fin n → Fin 2, wordMass p x * (∑ k, g (x k))^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg (wordMass_nonneg p hp x) (sq_nonneg _)
      _ ≤ _ := by rw [word_variance p g hs hg]; exact mul_le_mul_of_nonneg_left hm hn'.le
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) * δ^2)).mpr
  apply le_of_mul_le_mul_left _ hn'
  convert hle using 1
  ring

def reject (μ : Measure ℝ) (L : ℝ → Fin 2) (δ : ℝ) (s n : ℕ) :
    Set (Fin s → Block n) := ⋃ j : Fin s, ⋃ i : Fin 2, (fun x => x j) ⁻¹' overflow μ L δ n i

omit [IsProbabilityMeasure μ] in
theorem reject_measurable (hL : Measurable L) :
    MeasurableSet (reject μ L δ s n) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun i =>
    (measurable_pi_apply j) (overflow_measurable hL i)

theorem reject_bound (hL : Measurable L) (hn : 0 < n) (hδ : 0 < δ) :
    (iidSource μ (fun _ : Fin s => n)).real (reject μ L δ s n) ≤
      (s : ℝ) * (2 * (1 / (n * δ^2))) := by
  apply (measureReal_iUnion_fintype_le _).trans
  have he : (s : ℝ) * (2 * (1 / (n * δ^2))) = ∑ _ : Fin s, 2 * (1 / ((n : ℝ) * δ^2)) := by simp
  rw [he]
  apply sum_le_sum
  intro j _
  apply (measureReal_iUnion_fintype_le _).trans
  have h (i : Fin 2) :
      (iidSource μ (fun _ : Fin s => n)).real ((fun x => x j) ⁻¹' overflow μ L δ n i) ≤
      1 / (n * δ^2) := by
    have hm := measurePreserving_eval (fun _ : Fin s => scalarBlock μ n) j
    exact (congrArg ENNReal.toReal (hm.measure_preimage
      (overflow_measurable (μ := μ) (δ := δ) hL i).nullMeasurableSet)).trans_le
        (overflow_bound hL hn hδ i)
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

#print axioms Network.Source.reject_bound
end Network.Source
