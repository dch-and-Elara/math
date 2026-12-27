import Network.AlignGaussian
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace Network.Align
open Filter MeasureTheory Finset
open scoped _root_.Topology
variable {I B : Type} [Fintype I] [Fintype B]

private lemma tangent (l : ℕ) {u : ℝ} (hu : 0 < u) (hu' : 2*u ≤ 1) :
    (1-u)^l - l*u*(1-u)^(l-1) ≤ (1-2*u)^l := by
  induction l with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-2*u by linarith)
    rw [pow_succ _ n, pow_succ _ n, Nat.cast_succ, Nat.add_sub_cancel]
    apply le_trans _ h
    cases n with
    | zero => norm_num; linarith
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ _ n]
      have hpos : 0 ≤ (n+1 : ℝ)*u^2*(1-u)^n := by
        have : 0 ≤ 1-u := by linarith
        positivity
      linarith only [hpos]

def step (k : ℕ) := Real.sqrt ((1/2:ℝ)^k)
theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity
theorem step_le {j k : ℕ} (h : j ≤ k) : step k ≤ step j :=
  Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
theorem step_one (k : ℕ) : step k ≤ 1 := by simpa [step] using step_le (Nat.zero_le k)
theorem step_sq (k : ℕ) : step k ^ 2 = (1/2:ℝ)^k := Real.sq_sqrt (by positivity)

private lemma coefficient (l k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (1 - (1-step (k+1)^2)^l - l*step (k+1)^2*(1-step (k+1)^2)^(l-1))*a/step (k+1)^2 ≤
    2 * ((1-(1-step (k+1)^2)^l)*a/step (k+1)^2 - (1-(1-step k^2)^l)*a/step k^2) := by
  have he : step k ^ 2 = 2 * step (k+1)^2 := by rw [step_sq,step_sq,pow_succ]; ring
  have hu := sq_pos_of_pos (step_pos (k+1))
  have hh : 2 * step (k+1)^2 ≤ 1 := by
    rw [← he, step_sq]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have ht := mul_le_mul_of_nonneg_right (tangent l hu hh) ha
  rw [he]
  generalize step (k+1)^2 = u at *
  field_simp
  rw [mul_comm u 2]
  linarith only [ht]

theorem drop_bound (G : Chaos) {f : Vec I → Vec B} {K : ℝ} (hK : 0 ≤ K)
    (hf : Lip f K) (k : ℕ) :
    avg (remAvg f (step (k+1))) ≤ 2 * (avg (variance f (step (k+1))) - avg (variance f (step k))) := by
  obtain ⟨a,ha,h⟩ := G.parseval f K hK hf
  obtain ⟨_,_,hc,_⟩ := h _ (step_pos k) (step_one k)
  obtain ⟨_,_,hv,hr⟩ := h _ (step_pos (k+1)) (step_one (k+1))
  exact hasSum_le (fun l => coefficient l k _ (ha l)) hr ((hv.sub hc).mul_left 2)

/-- A single dyadic variance window for the whole broadcast, with no
    dependence of its length on the dimension. -/
theorem good_scale (G : Chaos) {f : Vec I → Vec B} {K : ℝ} (hK : 0 ≤ K)
    (hf : Lip f K) (m : ℕ) (hm : 0 < m) :
    ∃ t : ℝ, step m ≤ t ∧ t ≤ 1 ∧ avg (remAvg f t) ≤ 2 * size B * K^2 / m := by
  let V (k : ℕ) := avg (variance f (step k))
  obtain ⟨_,_,h⟩ := G.parseval f K hK hf
  have hcap : V m ≤ size B * K^2 := by
    have hv := (h _ (step_pos m) (step_one m)).1
    have ha := integral_mono hv (integrable_const (size B * K^2))
      (fun x => (G.poincare f K hK hf _ (step_pos m) (step_one m) x).1)
    simpa [V,avg] using ha
  have hv0 : 0 ≤ V 0 := avg_nn fun _ => avg_nn fun _ => sq_nn _
  by_contra! hn
  have hb : ∑ _k ∈ range m, (2 * size B * K^2 / (m : ℝ)) <
      ∑ k ∈ range m, 2 * (V (k+1) - V k) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne')
    exact fun k hk => (hn _ (step_le (mem_range.mp hk)) (step_one _)).trans_le
      (drop_bound G hK hf k)
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
    ← Finset.mul_sum, sum_range_sub] at hb
  linarith

#print axioms good_scale
end Network.Align