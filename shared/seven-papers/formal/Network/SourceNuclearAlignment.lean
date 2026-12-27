import Network.SourceNodeAlignment
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace Network.Source
open Align Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical

variable {I B O : Type} [Fintype I] [Fintype B] [Fintype O]

private theorem gaussian_coordinate_mean (i : I) : (∫ z : Vec I, z i ∂γ I) = 0 := by
  unfold γ
  rw [integral_eval,integral_id_gaussianReal]

private theorem coordinate_product_integrable (G : Chaos) {y : Vec I → Vec O}
    (hy : Continuous y) (hyi : Integrable (fun z => Align.sq (y z)) (γ I)) (i : I) :
    Integrable (fun z => z i • y z) (γ I) := by
  have hcont : Continuous (fun z : Vec I => z i • y z) := (continuous_apply i).smul hy
  apply (((G.scalar i).1.add hyi).div_const 2).mono' hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖z i • y z‖ ≤ (z i^2+Align.sq (y z))/2
  refine (pi_norm_le_iff_of_nonneg (by unfold Align.sq; positivity)).mpr fun j => ?_
  rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul]
  have h : (y z j)^2 ≤ Align.sq (y z) := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
  nlinarith only [sq_nonneg (|z i|-|y z j|),sq_abs (z i),sq_abs (y z j),h]

private theorem gaussian_coordinate_integrable (G : Chaos) (i : I) : Integrable (fun z : Vec I => z i) (γ I) := by
  apply (((G.scalar i).1.add (integrable_const (1:ℝ))).div_const 2).mono'
    (continuous_apply i).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖z i‖ ≤ (z i^2+1)/2
  rw [Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|z i|-1),sq_abs (z i)]

/-- The trace of a square coordinate map, using the standard Euclidean basis. -/
def coordinateTrace (A : Mat I I) : ℝ := LinearMap.trace ℝ (Vec I) A

theorem coordinateTrace_eq_sum (A : Mat I I) : coordinateTrace A = ∑ i, A (Pi.single i 1) i := by
  rw [coordinateTrace,LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ I)]
  simp [Matrix.trace,Matrix.diag]

theorem first_trace_pairing (G : Chaos) {f : Vec I → Vec O} {L t : ℝ} (hL : 0 ≤ L)
    (hf : Lip f L) (ht : 0 < t) (ht' : t ≤ 1) (x : Vec I) (P : Mat I I) (hp : Orth P) (T : Mat O I) :
    let y (z : Vec I) : Vec O := fun j => (f (rot t x z) j-mean f t x j)/t
    avg (fun z => dot (P z) (T (y z))) = coordinateTrace (P.comp (T.comp (first f t x))) := by
  classical
  intro y
  have hvar : Integrable (fun z => Align.sq (y z)) (γ I) := integrable_variation G hL hf ht ht' x
  have hy : Continuous y := by
    have hf0 : LipschitzWith (Real.toNNReal L) f := LipschitzWith.of_dist_le_mul fun u v => by
      apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
      intro j
      rw [Real.dist_eq,Real.coe_toNNReal L hL]
      exact hf u v _ dist_nonneg (fun i => by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _) j
    have hf1 := hf0.continuous
    unfold y rot
    fun_prop
  have hv (i : I) := coordinate_product_integrable G hy hvar i
  have hF (i : I) : (∫ z : Vec I, z i • y z ∂γ I) = first f t x (Pi.single i 1) := by
    funext j
    let l : Vec O →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change l (∫ z : Vec I, z i • y z ∂γ I) = _
    rw [← l.integral_comp_comm (hv i)]
    have hzc : Integrable (fun z : Vec I => mean f t x j*z i) (γ I) :=
      (gaussian_coordinate_integrable G i).const_mul _
    have hiy : Integrable (fun z : Vec I => z i*y z j) (γ I) := by
      have hm := l.integrable_comp (hv i)
      exact hm
    have hrot : Integrable (fun z : Vec I => f (rot t x z) j*z i) (γ I) := by
      have hm := (hiy.const_mul t).add hzc
      convert hm using 1
      funext z
      dsimp [y]
      field_simp
      ring
    have lint (z : Vec I) : l (z i • y z) = (f (rot t x z) j*z i-mean f t x j*z i)/t := by
      change z i*((f (rot t x z) j-mean f t x j)/t) = _
      ring
    simp_rw [lint]
    rw [integral_div,integral_sub hrot hzc,integral_const_mul,gaussian_coordinate_mean,mul_zero,sub_zero]
    simp [first,avg,Pi.single_apply,mul_ite]
  let A : Vec O →L[ℝ] Vec I := (P.comp T).toContinuousLinearMap
  let l (i : I) : Vec O →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp A
  have hlin (i : I) (z : Vec I) : (l i) (z i • y z) = z i*A (y z) i := by
    simp [l,smul_eq_mul]
  have hsum (i : I) : Integrable (fun z : Vec I => z i*A (y z) i) (γ I) := by
    simpa only [Function.comp_def,hlin] using (l i).integrable_comp (hv i)
  have hdot (z : Vec I) : dot (P z) (T (y z)) = ∑ i, z i*A (y z) i := hp.2 _ _
  simp_rw [hdot]
  unfold avg
  rw [coordinateTrace_eq_sum]
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  apply sum_congr rfl
  intro i _
  simp_rw [← hlin]
  rw [(l i).integral_comp_comm (hv i),hF i]
  rfl

/-- The real trace dual definition of the nuclear norm. -/
def nuclearDual (J : Mat I O) : ℝ :=
  sSup {a : ℝ | ∃ T : Mat O I, Bound T 1 ∧ a = |coordinateTrace (T.comp J)|}

theorem nuclear_alignment (G : Chaos) (M : NormalMGF)
    {f : Vec I → Vec B} {g : Vec B → Vec O} {K L t η a lam : ℝ}
    (hK : 0 ≤ K) (hf : Lip f K) (hL : 0 ≤ L) (hg : Lip g L)
    (ht : 0 < t) (ht' : t ≤ 1) (hη : 0 < η) (ha : 0 < a) (hlam : 0 < lam)
    (x : Vec I) (P : Mat I I) (hp : Orth P) :
    nuclearDual ((first (g ∘ f) t x).comp P) ≤
      η*(size I+size O*L^2)/2 + lam*(variance (g ∘ f) t x+size O*(L*η)^2) +
        ((2*a/η^2)*(remAvg f t x+hs ((first f t x).comp P))+size B*toll a)/lam := by
  classical
  have hOut : Lip (g ∘ f) (L*K) := by
    intro u v r hr h i
    exact (hg _ _ _ (mul_nonneg hK hr) (hf u v r hr h) i).trans_eq (by ring)
  unfold nuclearDual
  have h0 : (0:ℝ) ∈ {a : ℝ | ∃ T : Mat O I, Bound T 1 ∧
      a = |coordinateTrace (T.comp ((first (g ∘ f) t x).comp P))|} := by
    exact ⟨0,fun z => by simpa [Align.sq] using sq_nn z,by simp [coordinateTrace]⟩
  apply csSup_le ⟨0,h0⟩
  rintro a' ⟨T,hT,rfl⟩
  have hb := node_alignment_dual G M hK hf hL hg ht ht' hη ha hlam x P hp T hT
  have hpair := first_trace_pairing G (mul_nonneg hL hK) hOut ht ht' x P hp T
  dsimp only at hb hpair
  rw [hpair] at hb
  have htr : coordinateTrace (P.comp (T.comp (first (g ∘ f) t x))) =
      coordinateTrace (T.comp ((first (g ∘ f) t x).comp P)) := by
    let J := T.comp (first (g ∘ f) t x)
    change coordinateTrace (P.comp J) = coordinateTrace (J.comp P)
    exact LinearMap.trace_mul_comm ℝ P J
  rwa [htr] at hb

private theorem toll_log_bound {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1/2) :
    toll (-Real.log τ) ≤ 4*τ := by
  have h₁ : 0 < 1-τ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)
  rw [Real.log_inv] at h
  have h' : (1-τ)⁻¹-1 ≤ 2*τ := by
    have he : (1-τ)⁻¹-1 = τ/(1-τ) := by field_simp; ring
    rw [he,div_le_iff₀ h₁]
    nlinarith [mul_nonneg hτ.le (show 0 ≤ 1-2*τ by linarith)]
  unfold toll
  rw [neg_neg,Real.exp_log hτ]
  linarith

set_option maxHeartbeats 1500000 in
/-- Quantitative finite node estimate in trace dual norm. The Gaussian scale
    and base point are fixed before choosing the singular-value threshold. -/
theorem node_nuclear_cut (G : Chaos) (M : NormalMGF) (H : SVD)
    {f : Vec I → Vec B} {g : Vec B → Vec O} {K L t τ W N : ℝ}
    (hK : 0 ≤ K) (hf : Lip f K) (hL : 0 ≤ L) (hg : Lip g L)
    (ht : 0 < t) (ht' : t ≤ 1) (hτ : 0 < τ) (hτ₁ : τ ≤ 1/2)
    (hi : size I ≤ W*N) (hb : size B ≤ W*N) (ho : size O ≤ W*N) (x : Vec I) :
    let a := -Real.log τ
    let lam := Real.sqrt (τ*(1+a))
    ∃ (T : Mat B I) (P : Mat I I), Orth P ∧ Bound T τ⁻¹ ∧
      Bound ((first f t x).comp P) τ ∧ T.comp (first f t x) = LinearMap.id-P ∧
      nuclearDual ((first (g ∘ f) t x).comp P) ≤
        W*N*(Real.sqrt τ*((1+L^2)/2) + lam*((L*K)^2+L^2+4)) +
        (2*a/(τ*lam))*remAvg f t x := by
  intro a lam
  let J := first f t x
  let η := Real.sqrt τ
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hτ (by linarith))
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlamsq : lam^2 = τ*(1+a) := Real.sq_sqrt (by positivity)
  have hη : 0 < η := Real.sqrt_pos.mpr hτ
  have hηsq : η^2 = τ := Real.sq_sqrt hτ.le
  have hi0 : Orth (LinearMap.id : Mat I I) := ⟨fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨T,P,hp,_,hT,hJP,hrec⟩ := H.cut J LinearMap.id hi0 τ hτ
  refine ⟨T,P,hp,hT,hJP,by simpa using hrec,?_⟩
  have hOut : Lip (g ∘ f) (L*K) := by
    intro u v r hr h j
    exact (hg _ _ _ (mul_nonneg hK hr) (hf u v r hr h) j).trans_eq (by ring)
  have hvar := (G.projection _ _ (mul_nonneg hL hK) hOut t ht ht' x).1
  have hW : 0 ≤ W*N := (size_nonneg I).trans hi
  have hhs : hs (J.comp P) ≤ τ^2*(W*N) := by
    have hh := integral_mono (G.linear (J.comp P)) ((G.second I).1.const_mul (τ^2)) hJP
    have hsecond : (∫ z : Vec I, Align.sq z ∂γ I) = size I := (G.second I).2
    rw [integral_const_mul,hsecond] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  have ha₀ : 0 ≤ 2*a/τ := by positivity
  have htoll := toll_log_bound hτ hτ₁
  have hηle : η^2 ≤ 1 := by rw [hηsq]; linarith
  have hvar' : variance (g ∘ f) t x+size O*(L*η)^2 ≤ W*N*((L*K)^2+L^2) := by
    rw [mul_pow]
    have hlast := (mul_le_mul_of_nonneg_left hηle (sq_nonneg L)).trans_eq (mul_one _)
    exact (add_le_add (hvar.trans (mul_le_mul_of_nonneg_right ho (sq_nonneg _)))
      ((mul_le_mul_of_nonneg_left hlast (size_nonneg O)).trans (mul_le_mul_of_nonneg_right ho (sq_nonneg _)))) |>.trans_eq
      (by ring)
  have hcost : 2*a/τ*(remAvg f t x+hs (J.comp P))+size B*toll a ≤
      2*a/τ*remAvg f t x+4*(W*N)*lam^2 := by
    have hB := (mul_le_mul_of_nonneg_left htoll (size_nonneg B)).trans
      (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 4*τ))
    have hJ := mul_le_mul_of_nonneg_left hhs ha₀
    rw [mul_add,hlamsq]
    have heq : 2*a/τ*(τ^2*(W*N)) = 2*a*τ*(W*N) := by field_simp
    rw [heq] at hJ
    nlinarith only [hJ,hB,mul_nonneg (mul_nonneg ha.le hτ.le) hW]
  have hfirst : η*(size I+size O*L^2)/2 ≤ W*N*(η*((1+L^2)/2)) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hi (mul_le_mul_of_nonneg_right ho (sq_nonneg L))) hη.le
    linarith only [hh]
  have hn := nuclear_alignment G M hK hf hL hg ht ht' hη ha hlam x P hp
  rw [hηsq] at hn
  calc
    _ ≤ _ := hn
    _ ≤ W*N*(η*((1+L^2)/2)) + lam*(W*N*((L*K)^2+L^2)) +
        (2*a/τ*remAvg f t x+4*(W*N)*lam^2)/lam :=
      add_le_add (add_le_add hfirst (mul_le_mul_of_nonneg_left hvar' hlam.le))
        (div_le_div_of_nonneg_right hcost hlam.le)
    _ = _ := by field_simp; ring

#print axioms Network.Source.first_trace_pairing
#print axioms Network.Source.nuclear_alignment
#print axioms Network.Source.node_nuclear_cut
end Network.Source
