import Network.AlignScale

noncomputable section
namespace Network.Source
open Align Finset MeasureTheory

variable {I A : Type} [Fintype I] [Fintype A] {B : A → Type} [∀ i, Fintype (B i)]

/-- A single scale works for an arbitrary finite family of realized maps.
    The variance drop can be summed even when output dimensions differ. -/
theorem gaussian_family_scale (G : Chaos) (f : ∀ i, Vec I → Vec (B i)) (K : A → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hf : ∀ i, Lip (f i) (K i)) (start m : ℕ) (hm : 0 < m) :
    ∃ k ∈ Finset.range m, ∑ i, avg (remAvg (f i) (step (start+k+1))) ≤
      2*(∑ i, size (B i)*(K i)^2)/(m:ℝ) := by
  let V (k : ℕ) := ∑ i, avg (variance (f i) (step (start+k)))
  let C := ∑ i, size (B i)*(K i)^2
  have hcap : V m ≤ C := by
    apply sum_le_sum
    intro i _
    obtain ⟨_,_,h⟩ := G.parseval (f i) (K i) (hK i) (hf i)
    let j := start+m
    have hint := (h (step j) (step_pos _) (step_one _)).1
    simpa only [avg,integral_const,probReal_univ,one_smul] using
      integral_mono hint (integrable_const (size (B i)*(K i)^2))
        (fun x => (G.poincare (f i) (K i) (hK i) (hf i) _ (step_pos _) (step_one _) x).1)
  have h0 : 0 ≤ V 0 := sum_nonneg fun _ _ => avg_nn fun _ => avg_nn fun _ => sq_nn _
  have hdrop (k : ℕ) : ∑ i, avg (remAvg (f i) (step (start+k+1))) ≤ 2*(V (k+1)-V k) := by
    have hh := sum_le_sum (s := (univ : Finset A))
      (fun i _ => drop_bound G (hK i) (hf i) (start+k))
    unfold V
    rw [← Finset.mul_sum,Finset.sum_sub_distrib] at hh
    simpa only [Nat.add_assoc] using hh
  by_contra! hn
  have hh : (∑ _k ∈ range m, 2*C/(m:ℝ)) < ∑ k ∈ range m, 2*(V (k+1)-V k) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne') (fun k hk => (hn k hk).trans_le (hdrop k))
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    ← Finset.mul_sum,sum_range_sub] at hh
  linarith

/-- Averaging selects one actual base point against all residual terms and any
    additional nonnegative integrable loss on the same Gaussian space. -/
theorem gaussian_family_point (G : Chaos) (f : ∀ i, Vec I → Vec (B i)) (K : A → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hf : ∀ i, Lip (f i) (K i)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {loss : Vec I → ℝ} (hloss : Integrable loss (γ I)) :
    ∃ x, (∑ i, remAvg (f i) t x)+loss x ≤ (∑ i, avg (remAvg (f i) t))+avg loss := by
  have hR (i : A) : Integrable (remAvg (f i) t) (γ I) := by
    obtain ⟨_,_,h⟩ := G.parseval (f i) (K i) (hK i) (hf i)
    exact (h t ht ht').2.1
  let g (x : Vec I) := (∑ i, remAvg (f i) t x)+loss x
  have hg : Integrable g (γ I) := (integrable_finsetSum _ (fun i _ => hR i)).add hloss
  have he : avg g = (∑ i, avg (remAvg (f i) t))+avg loss := by
    unfold avg g
    rw [integral_add (integrable_finsetSum _ (fun i _ => hR i)) hloss,
      integral_finsetSum _ (fun i _ => hR i)]
  obtain ⟨x,hx⟩ := exists_le_integral (μ := γ I) hg
  exact ⟨x,hx.trans_eq he⟩

#print axioms Network.Source.gaussian_family_scale
#print axioms Network.Source.gaussian_family_point
end Network.Source
