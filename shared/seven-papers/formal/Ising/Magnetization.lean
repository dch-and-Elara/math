import Ising.Upper
import Ising.Threshold
import Ising.IID

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1800000

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def magnetization (s : State (∅ : Finset V) (fun _ ↦ false)) : ℝ :=
  ∑ i, spin (s.val i)

noncomputable def uniformSites (V : Type*) [Fintype V] [Nonempty V] : Law V where
  mass _ := (Fintype.card V : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have h : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    simp [sum_const, nsmul_eq_mul, h.ne']

noncomputable def sampleMag (k : ℕ) (u : Fin k → V)
    (s : State (∅ : Finset V) (fun _ ↦ false)) : ℝ :=
  ((Fintype.card V : ℝ) / k) * ∑ i, spin (s.val (u i))

lemma sampleMag_loss (k : ℕ) (hk : 0 < k) (t : ℝ)
    (s : State (∅ : Finset V) (fun _ ↦ false)) :
    ((uniformSites V).iid (Fin k)).mean (fun u ↦ (magnetization s - t * sampleMag k u s)^2) ≤
      (1-t)^2 * (magnetization s)^2 + t^2 * (Fintype.card V : ℝ)^2 / k := by
  let μ := uniformSites V
  let q := μ.iid (Fin k)
  let N : ℝ := Fintype.card V
  let S := magnetization s
  let m := μ.mean (fun i ↦ spin (s.val i))
  let E i := spin (s.val i) - m
  let Z (u : Fin k → V) := ∑ i, E (u i)
  let d := t * (N/k)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : m = S/N := by
    simp only [m, μ, Law.mean, uniformSites, ← mul_sum]
    change N⁻¹ * S = S/N
    rw [div_eq_mul_inv, mul_comm]
  have hE : μ.mean E = 0 := by rw [show E = _ from rfl, μ.mean_sub, μ.mean_const]; exact sub_self m
  have hZ : q.mean Z = 0 := by
    change q.mean (fun u ↦ ∑ i, E (u i)) = 0
    simp only [q, Law.mean_sum, Law.iid_mean_coord, hE, sum_const_zero]
  have hE2 : μ.mean (fun i ↦ (E i)^2) ≤ 1 := by
    have he i : (E i)^2 = 1 - 2*m*spin (s.val i) + m^2 := by
      change (spin (s.val i)-m)^2 = _
      nlinarith only [spin_sq (s.val i)]
    simp_rw [he, μ.mean_add, μ.mean_sub, μ.mean_const, μ.mean_smul]
    change 1 - 2*m*m + m^2 ≤ 1
    nlinarith only [sq_nonneg m]
  have hZ2 : q.mean (fun u ↦ (Z u)^2) ≤ k := by
    change (μ.iid (Fin k)).mean (fun u ↦ (∑ i, E (u i))^2) ≤ _
    rw [Law.iid_sum_centered_sq μ E hE, Fintype.card_fin]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE2 hk'.le
  have hrewrite (u : Fin k → V) :
      (S-t*sampleMag k u s)^2 =
        (((1-t)*S)^2 - (2*((1-t)*S)*d) * Z u + d^2 * (Z u)^2) := by
    have hZu : Z u = (∑ i, spin (s.val (u i))) - (k : ℝ)*m := by
      simp [Z, E, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hZu, hm]
    change (S-t*(N/k*∑ i, spin (s.val (u i))))^2 =
      (((1-t)*S)^2 - (2*((1-t)*S)*(t*(N/k))) *
        ((∑ i, spin (s.val (u i))) - k*(S/N)) + (t*(N/k))^2 *
        ((∑ i, spin (s.val (u i))) - k*(S/N))^2)
    field_simp
    ring
  change q.mean (fun u ↦ (S-t*sampleMag k u s)^2) ≤ _
  simp_rw [hrewrite, q.mean_add, q.mean_sub, q.mean_const, q.mean_smul, hZ, mul_zero, sub_zero]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hZ2 (sq_nonneg d)) _).trans_eq ?_
  change ((1-t)*S)^2 + (t*(N/k))^2*k = (1-t)^2*S^2 + t^2*N^2/k
  field_simp

private noncomputable def fixedMask (U : Finset V) : Law (Finset V) where
  mass W := if W = U then 1 else 0
  nonneg W := by split <;> norm_num
  total := by simp

private lemma fixedMask_mean (U : Finset V) (f : Finset V → ℝ) :
    (fixedMask U).mean f = f U := by simp [fixedMask, Law.mean, ite_mul]

lemma zero_magnetization_mean (J : Interaction V) : (zeroLaw J).mean magnetization = 0 := by
  unfold magnetization
  rw [Law.mean_sum]
  exact sum_eq_zero fun i _ ↦ zeroField_mean_spin J i

theorem magnetization_variance_rows (J : Interaction V) :
    variance (zeroLaw J) magnetization = ∑ i, ∑ j, corr J i j := by
  have h := corr_quad J (fun _ ↦ 1)
  unfold variance center
  simp only [zero_magnetization_mean, sub_zero]
  simpa only [quad, correlationMatrix, one_mul, mul_one, linearSpin, magnetization] using h.symm

private lemma mean_commute {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : Law Ω) (q : Law I) (e : I → Ω → ℝ) :
    q.mean (fun i ↦ μ.mean (e i)) = μ.mean (fun s ↦ q.mean (fun i ↦ e i s)) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  ring

/-- A fixed k-site mask with the matching magnetization lower bound. Repeated
draws are an auxiliary averaging device. A selected set of distinct sites can
be enlarged to k while keeping its predictor measurable. -/
theorem exists_magnetization_mask (J : Interaction V) (k : ℕ) (hk : 0 < k)
    (hkN : k ≤ Fintype.card V) (hv : 0 < variance (zeroLaw J) magnetization) :
    ∃ U : Finset V, U.card = k ∧
      variance (zeroLaw J) magnetization /
        (variance (zeroLaw J) magnetization + (Fintype.card V : ℝ)^2/k) ≤
          clue (zeroLaw J) magnetization U := by
  classical
  let μ := zeroLaw J
  let v := variance μ magnetization
  let E := (Fintype.card V : ℝ)^2/k
  let t := v/(v+E)
  let q := (uniformSites V).iid (Fin k)
  let loss u := μ.mean (fun s ↦ (magnetization s - t * sampleMag k u s)^2)
  have hE : 0 ≤ E := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hD : 0 < v+E := add_pos_of_pos_of_nonneg hv hE
  have hR : q.mean loss ≤ (1-t)*v := by
    dsimp only [loss]
    rw [mean_commute]
    apply (μ.mean_mono (sampleMag_loss k hk t)).trans
    rw [μ.mean_add, μ.mean_smul, μ.mean_const]
    have hM : μ.mean (fun s ↦ (magnetization s)^2) = v := by
      simp only [v, variance, center, show μ.mean magnetization = 0 from zero_magnetization_mean J, sub_zero]
    rw [hM]
    rw [mul_div_assoc]
    change (1-t)^2*v+t^2*E ≤ (1-t)*v
    apply le_of_eq
    dsimp [t]
    field_simp
    ring
  change ∃ U : Finset V, U.card = k ∧ t ≤ clue μ magnetization U
  by_contra! hbad
  have hStrict (u : Fin k → V) : (1-t)*v < loss u := by
    let U := (univ : Finset (Fin k)).image u
    have hU : U.card ≤ k := Finset.card_image_le.trans_eq (by simp)
    obtain ⟨W, hUW, _, hW⟩ := exists_subsuperset_card_eq U.subset_univ hU (by simpa using hkN)
    have hObs (A : Finset V) (s s' : State (∅ : Finset V) (fun _ ↦ false))
        (he : observe A s = observe A s') :
        (if W = A then t * sampleMag k u s else 0) =
          (if W = A then t * sampleMag k u s' else 0) := by
      by_cases hh : W = A
      · subst A
        simp only [ite_true, sampleMag]
        congr 2
        apply sum_congr rfl
        intro i _
        rw [(observe_eq_iff W s s').mp he (u i) (hUW (mem_image_of_mem _ (mem_univ _)))]
      · simp [hh]
    have hh := prediction_lower μ (gibbs_pos J 0 ∅ _) (fixedMask W) magnetization
      (fun A s ↦ if W = A then t * sampleMag k u s else 0) hObs hv
    simp only [jointClue, fixedMask_mean, ite_true] at hh
    change 1 - loss u / v ≤ clue μ magnetization W at hh
    have hz : 1 - loss u / v < t := hh.trans_lt (hbad W hW)
    have hp : 1 - t < loss u / v := by linarith
    exact (lt_div_iff₀ hv).mp hp
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq (u : Fin k → V) : 0 < q.mass u := by
    change 0 < ∏ _i : Fin k, (Fintype.card V : ℝ)⁻¹
    exact prod_pos (fun _ _ ↦ inv_pos.mpr hn)
  have hmean : q.mean (fun _ ↦ (1-t)*v) < q.mean loss :=
    sum_lt_sum_of_nonempty univ_nonempty fun u _ ↦ mul_lt_mul_of_pos_left (hStrict u) (hq u)
  rw [q.mean_const] at hmean
  exact (not_lt_of_ge hR) hmean

end Ising
