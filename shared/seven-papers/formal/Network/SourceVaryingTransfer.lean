import Network.SourceVaryingZoom
import Network.SourceCoupledZoom
import Network.SourceDyadicCoupling
import Mathlib.Probability.Independence.InfinitePi

namespace Network.Cantor.Varying.Profile
open Set Filter MeasureTheory ProbabilityTheory
open scoped _root_.Topology

variable (P : Profile)

noncomputable abbrev digitsLaw : Measure Bits := Measure.infinitePi (fun _ : ℕ => fair)

theorem affine_select (l : ℕ) : Source.Selects P.law (P.after l).law
    (fun z x => z+P.len l*x) := by
  let A : Set ℕ := {i | i < l}
  let B : Set ℕ := {i | l ≤ i}
  let g (x : Bits) := P.leftEnd x l
  let h (x : Bits) := (P.after l).point (fun i => x (l+i))
  have hg : Measurable g := by
    unfold g leftEnd
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((measurable_of_countable (fun p : Fin 2 => (p:ℝ))).comp
      (measurable_pi_apply i)).mul_const _
  have hh : Measurable h := (P.after l).continuous_point.measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (l+i))
  have hind := (iIndepFun_infinitePi (P := fun _ : ℕ => fair)
    (X := fun _ (x : Fin 2) => x) fun _ => measurable_id)
  have hd : Disjoint A B := disjoint_left.mpr fun i (ha : i < l) (hb : l ≤ i) => ha.not_ge hb
  have hprod := iIndepFun.indepFun_set A B hd hind (fun i => measurable_pi_apply i)
  let rehead (x : (i : A) → Fin 2) : Bits := fun i => if hi : i < l then x ⟨i,hi⟩ else 0
  let retail (x : (i : B) → Fin 2) : Bits := fun i => x ⟨l+i,Nat.le_add_right _ _⟩
  have hhead : Measurable rehead := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < l
    · simpa only [rehead,dite_eq_left hi] using (measurable_pi_apply (⟨i,hi⟩ : A))
    · simp [rehead,hi]
  have htail : Measurable retail := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have h' := hprod.comp (hg.comp hhead) ((P.after l).continuous_point.measurable.comp htail)
  have he : (fun x : Bits => g (rehead (fun i : A => x i.val))) = g := by
    funext x
    exact P.prefix_eq (fun i hi => by simp [rehead,hi])
  have hi : IndepFun g h digitsLaw := by
    simpa only [Function.comp_def,he,retail,h] using h'
  have hhmap : digitsLaw.map h = (P.after l).law := by
    let z (x : Bits) : Bits := fun i => x (l+i)
    have hz : Measurable z := measurable_pi_iff.mpr fun i => measurable_pi_apply (l+i)
    change digitsLaw.map ((P.after l).point ∘ z) = (P.after l).law
    rw [← Measure.map_map (P.after l).continuous_point.measurable hz]
    have hm : digitsLaw.map z = digitsLaw :=
      Measure.map_infinitePi_infinitePi_of_inj (fun i j e => Nat.add_left_cancel e)
    rw [hm]
    rfl
  let τ := digitsLaw.map g
  let _ : IsProbabilityMeasure τ := ⟨by
    change digitsLaw.map g univ = 1
    rw [Measure.map_apply hg MeasurableSet.univ]
    simp⟩
  apply Source.select_translate (τ := τ)
  have hj := hi.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable
  rw [hhmap] at hj
  rw [← hj,Measure.map_map (by fun_prop) (hg.prodMk hh)]
  have heq : (fun p : ℝ × ℝ => p.1 + P.len l * p.2) ∘ (fun x : Bits => (g x,h x)) = P.point :=
    funext fun x => (P.point_after l x).symm
  rw [heq]
  rfl

end Profile

open Profile Filter MeasureTheory
open scoped _root_.Topology

theorem burst_robust_transfer {s n : ℕ} (G : Topology s n) {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    RobustRegion G (burstProfile hr hr').law ⊆ RobustRegion G (fairLaw (1/2)) := by
  let P := burstProfile hr hr'
  let ν (k : ℕ) := (P.after (k^3)).law
  let δ (k : ℕ) := 2*((1/2-r)/(((k^3:ℕ):ℝ)+1))+(1/2:ℝ)^k
  have hd (k : ℕ) : 0 ≤ δ k := by unfold δ; have := sub_nonneg.mpr hr'.le; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => k^3) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_self_pow (by decide) k) tendsto_id
    have ht : Tendsto (fun k : ℕ => ((k^3:ℕ):ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hpow)
    have hg := (ht.const_div_atTop (1/2-r)).const_mul 2
    simpa only [zero_add,mul_zero,δ] using hg.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  exact Source.coupled_zoom_region G (π := digitsLaw) (νj := ν)
    (fun k => P.len_pos (k^3)) hd hlim (fun k => P.affine_select (k^3))
    (fun k => ⟨(P.after (k^3)).continuous_point.measurable,rfl⟩)
    (fair_point_preserving (by norm_num) (by norm_num)) (burst_zoom_bound hr hr')

#print axioms Network.Cantor.Varying.burst_robust_transfer
end Network.Cantor.Varying
