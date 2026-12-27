import Network.AlignTransfer
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace Network.Align
open MeasureTheory Filter Finset Real

/-- Orthogonal splicing of two independent standard normal vectors, and
    the ordinary real normal MGF for a fixed test vector. -/
structure GaussianLaw : Prop where
  splice : ∀ {I : Type} [Fintype I] (P : Mat I I), Orth P →
    ((γ I).prod (γ I)).map (fun w => w.1 - P w.1 + P w.2) = γ I
  fixed : ∀ {I : Type} [Fintype I] (A : Mat I I), Bound A 1 → ∀ v : Vec I,
    Integrable (fun z => exp (∑ i, v i * A z i)) (γ I) ∧
    avg (fun z => exp (∑ i, v i * A z i)) ≤ exp (sq v / 2)

variable {I : Type} [Fintype I]

theorem fixed_score (G : GaussianLaw) (A : Mat I I) (h : Bound A 1) (v : Vec I) :
    Integrable (fun z => exp (score (A z) v)) (γ I) ∧
    avg (fun z => exp (score (A z) v)) ≤ 1 := by
  obtain ⟨hi,hb⟩ := G.fixed A h v
  have he (z : Vec I) : exp (score (A z) v) =
      exp (∑ i, v i * A z i) / exp (sq v / 2) := by
    rw [← exp_sub]
    congr 1
    unfold score sq
    rw [← sum_sub_distrib,Finset.sum_div,Finset.sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Pi.sub_apply]
    ring
  simp_rw [he]
  refine ⟨hi.div_const _,?_⟩
  unfold avg
  rw [integral_div,div_le_iff₀ (exp_pos _),one_mul]
  exact hb

private theorem average_fiber (b : Vec I × Vec I → ℝ) (hb : Continuous b) (hn : ∀ x, 0 ≤ b x)
    (h : ∀ x, Integrable (fun y => b (x,y)) (γ I) ∧ (∫ y, b (x,y) ∂γ I) ≤ 1) :
    Integrable b ((γ I).prod (γ I)) ∧ (∫ w, b w ∂(γ I).prod (γ I)) ≤ 1 := by
  have hm : AEStronglyMeasurable b ((γ I).prod (γ I)) := hb.aestronglyMeasurable
  have hu : Integrable (fun x => ∫ y, b (x,y) ∂γ I) (γ I) := by
    apply (integrable_const (1:ℝ)).mono' hm.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => hn _))]
    exact (h x).2
  have hi : Integrable b ((γ I).prod (γ I)) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun x => (h x).1),?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact hu
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simpa using integral_mono hu (integrable_const (1:ℝ)) (fun x => (h x).2)

theorem conditional (G : GaussianLaw) : NormalMGF := by
  intro I _ P D hp hd u hu
  let b (z : Vec I) := exp (score (D (P z)) (u (z - P z)))
  let l (w : Vec I × Vec I) := w.1 - P w.1 + P w.2
  have hP := P.continuous_of_finiteDimensional
  have hD := D.continuous_of_finiteDimensional
  have hb : Continuous b := by unfold b score sq; fun_prop
  have hl : Continuous l := by unfold l; fun_prop
  have ha : Bound (D.comp P) 1 := by simpa using bound_comp hd (orth_bd hp)
  have he (w z : Vec I) : b (l (w,z)) = exp (score (D (P z)) (u (w-P w))) := by
    have hh : P (l (w,z)) = P z := by
      unfold l
      rw [map_add,map_sub,hp.1,hp.1,sub_self,zero_add]
    unfold b
    rw [hh]
    unfold l
    rw [add_sub_cancel_right]
  obtain ⟨hi,hle⟩ := average_fiber (b ∘ l) (hb.comp hl) (fun _ => (exp_pos _).le) (by
    intro w
    simp only [Function.comp_apply,he]
    exact fixed_score G (D.comp P) ha (u (w-P w)))
  change Integrable b (γ I) ∧ (∫ z, b z ∂γ I) ≤ 1
  have hmap : ((γ I).prod (γ I)).map l = γ I := G.splice P hp
  constructor
  · rw [← hmap]
    exact (integrable_map_measure hb.aestronglyMeasurable hl.aemeasurable).mpr hi
  · rw [← hmap,integral_map hl.aemeasurable hb.aestronglyMeasurable]
    exact hle

#print axioms conditional
end Network.Align