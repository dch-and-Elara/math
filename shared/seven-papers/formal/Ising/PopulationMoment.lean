import Ising.Population
import Ising.Dilute

namespace Ising

open Finset
open scoped BigOperators
set_option maxHeartbeats 1400000

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def sampledSum (f : V → ℝ) (U : Finset V) : ℝ := ∑ i, picked U i * f i

noncomputable def populationEstimate (k : ℕ) (f : V → ℝ) (U : Finset V) : ℝ :=
  ((Fintype.card V : ℝ) / k) * sampledSum f U

lemma sampledSum_mean (k : ℕ) (hk : k ≤ Fintype.card V) (f : V → ℝ) :
    (uniformSizeMask k hk).mean (sampledSum f) =
      ((k : ℝ) / Fintype.card V) * ∑ i, f i := by
  unfold sampledSum
  rw [Law.mean_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show (fun U ↦ picked U i * f i) = (fun U ↦ f i * picked U i) from
    funext fun U ↦ mul_comm _ _, Law.mean_smul, uniformSize_one]
  exact mul_comm _ _

theorem populationEstimate_unbiased (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ Fintype.card V) (f : V → ℝ) :
    (uniformSizeMask k hk).mean (populationEstimate k f) = ∑ i, f i := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (hk₀.trans_le hk)
  unfold populationEstimate
  rw [Law.mean_smul, sampledSum_mean]
  field_simp

lemma sampledSum_second (k : ℕ) (hk : k ≤ Fintype.card V) (f : V → ℝ) :
    let N : ℝ := Fintype.card V
    let p := (k : ℝ) / N
    let q := p * (((k : ℝ) - 1) / (N - 1))
    (uniformSizeMask k hk).mean (fun U ↦ (sampledSum f U)^2) =
      q * (∑ i, f i)^2 + (p-q) * ∑ i, (f i)^2 := by
  classical
  dsimp only
  let N : ℝ := Fintype.card V
  let p := (k : ℝ) / N
  let q := p * (((k : ℝ) - 1) / (N - 1))
  let μ : Law (Finset V) := uniformSizeMask k hk
  change μ.mean (fun U ↦ (sampledSum f U)^2) = q * (∑ i, f i)^2 + (p-q) * ∑ i, (f i)^2
  have hpt (i j : V) (U : Finset V) : (picked U i * f i) * (picked U j * f j) =
      (f i * f j) * (picked U i * picked U j) := by ring
  have hproduct (i j : V) :
      (f i * f j) * μ.mean (fun U ↦ picked U i * picked U j) =
        q * (f i * f j) + (if j = i then (p-q)*(f i)^2 else 0) := by
    by_cases h : j = i
    · subst j
      have he : (fun U : Finset V ↦ picked U i * picked U i) = fun U ↦ picked U i := by
        funext U
        by_cases h : i ∈ U <;> simp [picked, h]
      rw [he]
      change (f i*f i) * (uniformSizeMask k hk).mean (fun U ↦ picked U i) = _
      rw [uniformSize_one]
      simp only [ite_true]
      change (f i*f i)*p = _
      ring
    · change (f i*f j) * (uniformSizeMask k hk).mean (fun U ↦ picked U i * picked U j) = _
      rw [uniformSize_two k hk (Ne.symm h)]
      simp [h]
      change f i * f j * q = _
      ring
  unfold sampledSum
  simp_rw [pow_two, sum_mul, mul_sum]
  simp_rw [hpt, μ.mean_sum, μ.mean_smul, hproduct, sum_add_distrib]
  have hmain : (∑ i, ∑ j, q * (f i * f j)) = q * (∑ i, f i)^2 := by
    simp only [pow_two, mul_sum, sum_mul]
    exact sum_comm
  have hdiag : (∑ i, ∑ j, if j = i then (p-q)*(f i)^2 else 0) =
      (p-q) * ∑ i, (f i)^2 := by simp [mul_sum]
  rw [hmain, hdiag]
  simp only [pow_two, mul_sum]

theorem populationEstimate_mse (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ Fintype.card V)
    (hN : 1 < Fintype.card V) (f : V → ℝ) :
    let N : ℝ := Fintype.card V
    (uniformSizeMask k hk).mean (fun U ↦ (populationEstimate k f U - ∑ i, f i)^2) =
      (N / k) * ((N-k)/(N-1)) * ((∑ i, (f i)^2) - (∑ i, f i)^2/N) := by
  dsimp only
  let N : ℝ := Fintype.card V
  let S := ∑ i, f i
  let μ : Law (Finset V) := uniformSizeMask k hk
  have hN' : 1 < N := by dsimp [N]; exact_mod_cast hN
  have hN0 : 0 < N := zero_lt_one.trans hN'
  have hh : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hsq (U : Finset V) : (populationEstimate k f U - S)^2 =
      (N/k)^2 * (sampledSum f U)^2 - (2*S) * populationEstimate k f U + S^2 := by
    unfold populationEstimate N
    ring
  change μ.mean (fun U ↦ (populationEstimate k f U - S)^2) = _
  simp only [hsq, μ.mean_add, μ.mean_sub, μ.mean_const, μ.mean_smul]
  change (N/k)^2 * (uniformSizeMask k hk).mean (fun U ↦ (sampledSum f U)^2) -
    (2*S) * (uniformSizeMask k hk).mean (populationEstimate k f) + S^2 = _
  rw [sampledSum_second, populationEstimate_unbiased k hk₀ hk]
  change (N/k)^2 *
    ((k/N*((k-1)/(N-1)))*S^2 + (k/N-k/N*((k-1)/(N-1)))*∑ i, (f i)^2)
      - (2*S)*S + S^2 = (N/k)*((N-k)/(N-1))*((∑ i, (f i)^2)-S^2/N)
  field_simp
  ring

variable [Nonempty V]

noncomputable def maskMagEstimate (k : ℕ) (U : Finset V)
    (s : State (∅ : Finset V) (fun _ ↦ false)) : ℝ :=
  populationEstimate k (fun i ↦ spin (s.val i)) U

omit [Nonempty V] in
theorem maskMagEstimate_conditional_mse (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ Fintype.card V)
    (hN : 1 < Fintype.card V) (s : State (∅ : Finset V) (fun _ ↦ false)) :
    let N : ℝ := Fintype.card V
    (uniformSizeMask k hk).mean (fun U ↦ (maskMagEstimate k U s - magnetization s)^2) =
      (N^2/k) * ((N-k)/(N-1)) * (1-(magnetization s)^2/N^2) := by
  dsimp only
  unfold maskMagEstimate
  let N : ℝ := Fintype.card V
  have hN' : 0 < N := by dsimp [N]; exact_mod_cast (zero_lt_one.trans hN)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hN1 : 1 < N := by dsimp [N]; exact_mod_cast hN
  rw [show magnetization s = ∑ i, spin (s.val i) from rfl, populationEstimate_mse k hk₀ hk hN]
  simp only [spin_sq, sum_const, card_univ, nsmul_eq_mul, mul_one]
  change (N/k)*((N-k)/(N-1))*(N-(magnetization s)^2/N) =
    N^2/k*((N-k)/(N-1))*(1-(magnetization s)^2/N^2)
  field_simp

lemma Law.mean_swap {Ω I : Type*} [Fintype Ω] [Fintype I] (μ : Law Ω) (q : Law I)
    (f : I → Ω → ℝ) :
    q.mean (fun i ↦ μ.mean (f i)) = μ.mean (fun s ↦ q.mean (fun i ↦ f i s)) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  ring

theorem uniformSize_zeroField_mse (J : Interaction V) (k : ℕ) (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card V) (hN : 1 < Fintype.card V) :
    let N : ℝ := Fintype.card V
    (uniformSizeMask k hk).mean (fun U ↦ (zeroLaw J).mean
      (fun s ↦ (maskMagEstimate k U s - magnetization s)^2)) =
        (N^2/k) * ((N-k)/(N-1)) * (1-variance (zeroLaw J) magnetization/N^2) := by
  dsimp only
  let μ := zeroLaw J
  let N : ℝ := Fintype.card V
  rw [Law.mean_swap]
  simp_rw [maskMagEstimate_conditional_mse k hk₀ hk hN]
  change μ.mean (fun s ↦ (N^2/k)*((N-k)/(N-1))*(1-(magnetization s)^2/N^2)) = _
  simp_rw [μ.mean_smul, μ.mean_sub, μ.mean_const,
    div_eq_mul_inv _ (N^2), mul_comm ((magnetization _)^2), μ.mean_smul]
  have hV : μ.mean (fun s ↦ (magnetization s)^2) = variance μ magnetization := by
    simp [variance, center, show μ.mean magnetization = 0 from zero_magnetization_mean J]
  rw [hV]
  ring

theorem uniformSize_transitive_mse (J : Interaction V) (k : ℕ) (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card V) (hN : 1 < Fintype.card V) {χ : ℝ}
    (hχ : ∀ i, rowSusceptibility J i = χ) :
    let N : ℝ := Fintype.card V
    (uniformSizeMask k hk).mean (fun U ↦ (zeroLaw J).mean
      (fun s ↦ (maskMagEstimate k U s - magnetization s)^2)) =
        (N^2/k) * ((N-k)/(N-1)) * (1-χ/N) := by
  dsimp only
  let N : ℝ := Fintype.card V
  have hN' : 0 < N := by dsimp [N]; exact_mod_cast (zero_lt_one.trans hN)
  have hV : variance (zeroLaw J) magnetization = N*χ := by
    rw [magnetization_variance_rows]
    change ∑ i, rowSusceptibility J i = _
    simp [hχ, sum_const, nsmul_eq_mul, N]
  rw [uniformSize_zeroField_mse J k hk₀ hk hN, hV]
  change (N^2/k)*((N-k)/(N-1))*(1-N*χ/N^2) = (N^2/k)*((N-k)/(N-1))*(1-χ/N)
  field_simp

omit [Nonempty V] in
theorem uniformSize_magnetization_clue_lower_of_pos
    (μ : Law (State (∅ : Finset V) (fun _ ↦ false))) (hμ : ∀ s, 0 < μ.mass s) (k : ℕ) (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card V) (hv : 0 < variance μ magnetization) :
    let q := uniformSizeMask k hk
    let E := q.mean (fun U ↦ μ.mean (fun s ↦ (maskMagEstimate k U s - magnetization s)^2))
    variance μ magnetization / (variance μ magnetization + E) ≤ jointClue μ q magnetization := by
  dsimp only
  let q : Law (Finset V) := uniformSizeMask k hk
  let H := maskMagEstimate (V := V) k
  let S := magnetization (V := V)
  let v := variance μ S
  let E := q.mean (fun U ↦ μ.mean (fun s ↦ (H U s - S s)^2))
  let t := v/(v+E)
  let m := μ.mean S
  let P U s := m+t*(H U s-m)
  have he : 0 ≤ E := q.mean_nonneg (fun U ↦ μ.mean_nonneg (fun s ↦ sq_nonneg _))
  have hD : 0 < v+E := add_pos_of_pos_of_nonneg hv he
  have hObs (U : Finset V) (s s' : State (∅ : Finset V) (fun _ ↦ false))
      (ho : observe U s = observe U s') : P U s = P U s' := by
    have h : H U s = H U s' := by
      unfold H maskMagEstimate populationEstimate sampledSum
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ U
      · simp [picked, hi, (observe_eq_iff U s s').mp ho i hi]
      · simp [picked, hi]
    simp only [P, h]
  have hloss : q.mean (fun U ↦ μ.mean (fun s ↦ (S s-P U s)^2)) =
      (1-t)^2*v+t^2*E := by
    have halg U s : (S s-P U s)^2 = (1-t)^2*(S s-m)^2 -
        (2*(1-t)*t*(S s-m))*(H U s-S s) + t^2*(H U s-S s)^2 := by
      unfold P
      ring
    rw [Law.mean_swap]
    have hc s : q.mean (fun U ↦ H U s) = S s :=
      populationEstimate_unbiased k hk₀ hk (fun i ↦ spin (s.val i))
    simp only [halg, q.mean_add, q.mean_sub, q.mean_smul, q.mean_const, hc, sub_self,
      mul_zero, sub_zero, μ.mean_add, μ.mean_smul]
    have hV : μ.mean (fun s ↦ (S s-m)^2) = v := rfl
    rw [hV, ← Law.mean_swap]
  have h := prediction_lower μ hμ q S P hObs hv
  rw [hloss] at h
  change t ≤ jointClue μ q S
  apply le_trans _ h
  apply le_of_eq
  change t = 1 - ((1-t)^2*v+t^2*E)/v
  have hv' : 0 < v := hv
  dsimp [t]
  field_simp
  ring

omit [Nonempty V] in
theorem uniformSize_magnetization_clue_lower (J : Interaction V) (k : ℕ) (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card V) (hv : 0 < variance (zeroLaw J) magnetization) :
    let μ := zeroLaw J
    let q := uniformSizeMask k hk
    let E := q.mean (fun U ↦ μ.mean (fun s ↦ (maskMagEstimate k U s - magnetization s)^2))
    variance μ magnetization / (variance μ magnetization + E) ≤ jointClue μ q magnetization :=
  uniformSize_magnetization_clue_lower_of_pos (zeroLaw J) (gibbs_pos J 0 ∅ _) k hk₀ hk hv

omit [Nonempty V] in
/-- A deterministic witness of the exact sample size, also for nonzero fields. -/
theorem exists_uniformSize_magnetization_mask
    (μ : Law (State (∅ : Finset V) (fun _ ↦ false))) (hμ : ∀ s, 0 < μ.mass s)
    (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ Fintype.card V) (hN : 1 < Fintype.card V)
    (hv : 0 < variance μ magnetization) :
    ∃ U : Finset V, U.card = k ∧ variance μ magnetization /
      (variance μ magnetization + (Fintype.card V:ℝ)^2/k) ≤ clue μ magnetization U := by
  classical
  let q : Law (Finset V) := uniformSizeMask k hk
  let E := q.mean (fun U ↦ μ.mean (fun s ↦ (maskMagEstimate k U s - magnetization s)^2))
  let v := variance μ magnetization
  let N := (Fintype.card V : ℝ)
  let L := v/(v+N^2/k)
  have hE : 0 ≤ E := q.mean_nonneg (fun _ ↦ μ.mean_nonneg (fun _ ↦ sq_nonneg _))
  have hN' : 1 < N := by unfold N; exact_mod_cast hN
  have hnk : (k:ℝ) ≤ N := by unfold N; exact_mod_cast hk
  have hkn : (1:ℝ) ≤ k := by exact_mod_cast hk₀
  have hcorr : (N-k)/(N-1) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hN')).mpr (by rw [one_mul]; linarith)
  have hcorr₀ : 0 ≤ (N-k)/(N-1) := div_nonneg (sub_nonneg.mpr hnk) (by linarith)
  have hEN : E ≤ N^2/k := by
    change q.mean _ ≤ _
    rw [Law.mean_swap, ← μ.mean_const (N^2/k)]
    apply μ.mean_mono
    intro s
    rw [maskMagEstimate_conditional_mse k hk₀ hk hN]
    change N^2/k*((N-k)/(N-1))*(1-(magnetization s)^2/N^2) ≤ _
    have hsq := div_nonneg (sq_nonneg (magnetization s)) (sq_nonneg N)
    apply (mul_le_of_le_one_right (by positivity) (by linarith only [hsq])).trans
    exact mul_le_of_le_one_right (by positivity) hcorr
  have hlow : L ≤ jointClue μ q magnetization :=
    (div_le_div_of_nonneg_left hv.le (add_pos_of_pos_of_nonneg hv hE)
      (add_le_add_right hEN v)).trans (uniformSize_magnetization_clue_lower_of_pos μ hμ k hk₀ hk hv)
  by_contra! h
  have he : ((univ : Finset V).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa only [card_univ] using hk)
  change L ≤ q.mean (clue μ magnetization) at hlow
  rw [uniformSizeMask_mean] at hlow
  have hcard : 0 < (((univ : Finset V).powersetCard k).card : ℝ) := by exact_mod_cast he.card_pos
  have hs := sum_lt_sum_of_nonempty he (fun U hU ↦ h U (mem_powersetCard.mp hU).2)
  simp only [sum_const, nsmul_eq_mul] at hs
  exact (not_lt_of_ge ((le_div_iff₀ hcard).mp hlow)) (by simpa only [mul_comm L] using hs)

theorem uniformSize_transitive_clue_corrected (J : Interaction V) (k : ℕ) (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card V) (hN : 1 < Fintype.card V) (hv : 0 < variance (zeroLaw J) magnetization)
    {χ : ℝ} (hχ : ∀ i, rowSusceptibility J i = χ) :
    let v := variance (zeroLaw J) magnetization
    let N : ℝ := Fintype.card V
    v / (v + (N^2/k)*((N-k)/(N-1))*(1-χ/N)) ≤
      jointClue (zeroLaw J) (uniformSizeMask k hk) magnetization := by
  have h := uniformSize_magnetization_clue_lower J k hk₀ hk hv
  dsimp only at h ⊢
  rw [uniformSize_transitive_mse J k hk₀ hk hN hχ] at h
  exact h

end Ising
