import OddWheelActualAffineChart
import OddWheelOriginalCurvature
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Entire original L30, old UID 25e2aad6d88834a39d0b. Genuine
two-coordinate variations of the original feasible matching laws:
neither equality of derivatives nor the profile is an input. -/
namespace MFS.OddWheelActualInterior
open MFS.OddWheelWorstRoot
open MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelWorstRoot.Coordinates.AffineChart
open MFS.OddWheelCurvature
open Set Filter
open scoped BigOperators Topology
noncomputable section

def score {r : ℕ} (x : Vect r) : ℝ := ∑ i, phi (x i)
def Maximal {r : ℕ} (P : Law r) : Prop :=
  ∀ Q : Law r, score (rimMass Q) ≤ score (rimMass P)

def actualPlane {r : ℕ} (P : Law r) : Plane r r :=
  ⟨rimMass P,total_rim_mass P⟩

private theorem actual_positive_locus {r} (P : Law r) (h : ∀ i,0<spoke P i) :
    actualPlane P∈PositiveSpokes r := by
  intro i
  change 0<rimToSpoke r (rimMass P) i
  rw [rimToSpoke_apply,← spoke_from_rim]
  exact h i

private theorem positive_plane_realized {r} (x : Plane r r) (h : x∈PositiveSpokes r) :
    ∃ Q : Law r, rimMass Q=x.val := by
  let p := rimSpokeEquiv r x
  obtain ⟨Q,hQ⟩ := law_for_every_spoke_vector p.val (fun i=>(h i).le) p.property
  refine ⟨Q,rimMap_injective r ?_⟩
  funext i
  rw [rimToSpoke_apply, ← spoke_from_rim]
  exact hQ i

def moved {r} (x : Vect r) (i j : Vertex r) (t : ℝ) (k : Vertex r) : ℝ :=
  x k + (if k=i then t else 0) - (if k=j then t else 0)

@[simp] theorem moved_zero {r} (x : Vect r) (i j : Vertex r) : moved x i j 0=x := by
  funext k
  simp [moved]

private theorem moved_sum {r} (x : Vect r) (i j : Vertex r) (t : ℝ) :
    (∑ k,moved x i j t k)=∑ k,x k := by
  unfold moved
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp

def movedPlane {r} (x : Plane r r) (i j : Vertex r) (t : ℝ) : Plane r r :=
  ⟨moved x.val i j t,(moved_sum x.val i j t).trans x.property⟩

private theorem continuous_movedPlane {r} (x : Plane r r) (i j : Vertex r) :
    Continuous (movedPlane x i j) := by
  have h : Continuous (moved x.val i j) := by
    apply continuous_pi
    intro k
    have hi : Continuous (fun t : ℝ=>if k=i then t else 0) := by
      by_cases hk : k=i
      · simp only [if_pos hk]; exact continuous_id
      · simp only [if_neg hk]; exact continuous_const
    have hj : Continuous (fun t : ℝ=>if k=j then t else 0) := by
      by_cases hk : k=j
      · simp only [if_pos hk]; exact continuous_id
      · simp only [if_neg hk]; exact continuous_const
    exact (continuous_const.add hi).sub hj
  exact h.subtype_mk _

def tail {r} (x : Vect r) (i j : Vertex r) : ℝ :=
  ∑ k ∈ (Finset.univ.erase i).erase j,phi (x k)

def pairScore {r} (x : Vect r) (i j : Vertex r) (t : ℝ) : ℝ :=
  phi (x i+t)+phi (x j-t)+tail x i j

private theorem moved_score {r} (x : Vect r) (i j : Vertex r) (hne : i≠j) (t : ℝ) :
    score (moved x i j t)=pairScore x i j t := by
  have hem : j∈(Finset.univ : Finset (Vertex r)).erase i := by simp [Ne.symm hne]
  have h1 := Finset.sum_erase_add (Finset.univ.erase i) (fun k=>phi (moved x i j t k)) hem
  have h2 := Finset.sum_erase_add Finset.univ (fun k=>phi (moved x i j t k)) (Finset.mem_univ i)
  have hs : (∑k∈(Finset.univ.erase i).erase j,phi (moved x i j t k))=tail x i j := by
    apply Finset.sum_congr rfl
    intro k hk
    have hnotj := (Finset.mem_erase.mp hk).1
    have hnoti := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [moved,hnotj,hnoti]
  rw [hs] at h1
  have hi : moved x i j t i=x i+t := by simp [moved,hne]
  have hj : moved x i j t j=x j-t := by simp [moved,Ne.symm hne]
  simp only [hj] at h1
  simp only [hi] at h2
  unfold score pairScore
  linarith only [h1,h2]

/-- The perturbation need not be postulated feasible: near zero the actual
  two changed rim marginals come from matching laws with their real spokes. -/
theorem pair_local_max {r} (P : Law r) (hp : ∀ i,0<spoke P i)
    (hm : Maximal P) (i j : Vertex r) (hne : i≠j) :
    IsLocalMax (pairScore (rimMass P) i j) 0 := by
  have h0 : movedPlane (actualPlane P) i j 0 = actualPlane P := by
    apply Subtype.ext
    exact moved_zero _ _ _
  have ho := ((positive_spoke_locus_open r).preimage (continuous_movedPlane (actualPlane P) i j)).mem_nhds
    (show movedPlane (actualPlane P) i j 0∈PositiveSpokes r by rw [h0]; exact actual_positive_locus P hp)
  show ∀ᶠ t in 𝓝 (0:ℝ), pairScore (rimMass P) i j t≤pairScore (rimMass P) i j 0
  filter_upwards [ho] with t ht
  obtain ⟨Q,hQ⟩ := positive_plane_realized (movedPlane (actualPlane P) i j t) ht
  change rimMass Q=moved (rimMass P) i j t at hQ
  have h := hm Q
  rw [hQ,moved_score _ _ _ hne] at h
  rw [← moved_score (rimMass P) i j hne 0,moved_zero]
  exact h

private theorem pair_hasDerivAt {r} (x : Vect r) (i j : Vertex r) (t : ℝ)
    (hi : x i+t∈Ioo 0 1) (hj : x j-t∈Ioo 0 1) :
    HasDerivAt (pairScore x i j) (dphi (x i+t)-dphi (x j-t)) t := by
  have hu : HasDerivAt (fun s=>x i+s) (1:ℝ) t := by
    simpa using! (hasDerivAt_const t (x i)).add (hasDerivAt_id' t)
  have hv : HasDerivAt (fun s=>x j-s) (-1:ℝ) t := by
    simpa using! (hasDerivAt_const t (x j)).sub (hasDerivAt_id' t)
  have h1 := (phi_hasDerivAt hi).comp t hu
  have h2 := (phi_hasDerivAt hj).comp t hv
  convert (h1.add h2).add_const (tail x i j) using 1 <;> try rfl
  ring

private theorem rim_inner {r} (hr : 1≤r) (P : Law r) (hp : ∀ i,0<spoke P i) (i : Vertex r) :
    rimMass P i∈Ioo 0 1 :=
  all_rim_coordinates_interior hr (actual_positive_locus P hp) i

theorem stationary_at_actual_max {r} (hr : 1≤r) (P : Law r) (hp : ∀ i,0<spoke P i)
    (hm : Maximal P) (i j : Vertex r) : deriv phi (rimMass P i)=deriv phi (rimMass P j) := by
  by_cases hne : i=j
  · rw [hne]
  · have hi := rim_inner hr P hp i
    have hj := rim_inner hr P hp j
    have hd := (pair_hasDerivAt (rimMass P) i j 0 (by simpa using hi) (by simpa using hj)).deriv
    rw [(pair_local_max P hp hm i j hne).deriv_eq_zero,add_zero,sub_zero] at hd
    rw [(phi_hasDerivAt hi).deriv,(phi_hasDerivAt hj).deriv]
    linarith only [hd]

private theorem on_high_strict_convex : StrictConvexOn ℝ (Ioo z0 1) phi :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) continuous_phi.continuousOn
    fun _ h => phi_second_pos ⟨(lt_trans (by norm_num) z0_bounds.1).trans h.1,h.2⟩ h.1

private theorem strict_midpoint {a t : ℝ} (ht : 0<t)
    (hplus : a+t∈Ioo z0 1) (hminus : a-t∈Ioo z0 1) :
    phi a < (phi (a+t)+phi (a-t))/2 := by
  have h := on_high_strict_convex.2 hplus hminus
    (by linarith only [ht] : a+t≠a-t)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at h
  have e : (1/2:ℝ)*(a+t)+(1/2)*(a-t)=a := by ring
  rw [e] at h
  linarith only [h]

private theorem both_near {u : ℝ} (h : u∈Ioo z0 1) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), u+t∈Ioo z0 1 ∧ u-t∈Ioo z0 1 := by
  have ha0 : (0:ℝ)∈(fun t:ℝ=>u+t) ⁻¹' Ioo z0 1 := by
    change u+0∈Ioo z0 1
    simpa only [add_zero] using h
  have hb0 : (0:ℝ)∈(fun t:ℝ=>u-t) ⁻¹' Ioo z0 1 := by
    change u-0∈Ioo z0 1
    simpa only [sub_zero] using h
  have ha := (isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds ha0
  have hb := (isOpen_Ioo.preimage (continuous_const.sub continuous_id)).mem_nhds hb0
  filter_upwards [ha,hb] with t ht ht' using ⟨ht,ht'⟩

theorem at_most_one_high {r} (hr : 1≤r) (P : Law r) (hp : ∀ i,0<spoke P i)
    (hm : Maximal P) (i j : Vertex r) (hi : z0<rimMass P i) (hj : z0<rimMass P j) : i=j := by
  by_contra hne
  let g := pairScore (rimMass P) i j
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), g t≤g 0 := pair_local_max P hp hm i j hne
  have hcont : Tendsto (fun t:ℝ=>-t) (𝓝 0) (𝓝 (0:ℝ)) := by
    have hc : ContinuousAt (fun t:ℝ=>-t) 0 := continuous_neg.continuousAt
    change Tendsto (fun t:ℝ=>-t) (𝓝 0) (𝓝 (-(0:ℝ))) at hc
    simpa only [neg_zero] using hc
  have hg' : ∀ᶠ t in 𝓝 (0:ℝ), g (-t)≤g 0 := hcont.eventually hg
  have hI : rimMass P i ∈ Ioo z0 1 := ⟨hi,(rim_inner hr P hp i).2⟩
  have hJ : rimMass P j ∈ Ioo z0 1 := ⟨hj,(rim_inner hr P hp j).2⟩
  have hh : {t : ℝ | (rimMass P i+t∈Ioo z0 1 ∧ rimMass P i-t∈Ioo z0 1) ∧
        (rimMass P j+t∈Ioo z0 1 ∧ rimMass P j-t∈Ioo z0 1) ∧ g t≤g 0 ∧ g (-t)≤g 0}∈𝓝 (0:ℝ) := by
    filter_upwards [both_near hI,both_near hJ,hg,hg'] with t hIt hJt hgt hgt' using
      ⟨hIt,hJt,hgt,hgt'⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hh
  let t := δ/2
  have ht : 0<t := by dsimp [t]; positivity
  have htδ : t∈Metric.ball (0:ℝ) δ := by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    dsimp [t]
    linarith only [hδ]
  obtain ⟨⟨hi1,hi2⟩,⟨hj1,hj2⟩,hm1,hm2⟩ := hs htδ
  have h1 := strict_midpoint ht hi1 hi2
  have h2 := strict_midpoint ht hj1 hj2
  simp only [g,pairScore,sub_eq_add_neg,neg_zero,neg_neg,add_zero] at hm1 hm2
  simp only [sub_eq_add_neg] at h1 h2
  linarith only [h1,h2,hm1,hm2]

private theorem der_low_strict : StrictAntiOn (deriv phi) (Ioc 0 z0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx
    exact (actual_second_hasDerivAt ⟨hx.1,hx.2.trans_lt z0_bounds.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact phi_second_neg ⟨hx.1,hx.2.trans z0_bounds.2⟩ hx.2

private theorem der_high_strict : StrictMonoOn (deriv phi) (Ico z0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx
    exact (actual_second_hasDerivAt ⟨(lt_trans (by norm_num) z0_bounds.1).trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact phi_second_pos ⟨(lt_trans (by norm_num) z0_bounds.1).trans hx.1,hx.2⟩ hx.1

private theorem actual_pred_ne {r : ℕ} (hr : 1≤r) (j : Vertex r) : pred j≠j := by
  intro h
  have h' := congrArg Fin.val h
  change (if j.val=0 then 2*r else j.val-1)=j.val at h'
  split at h' <;> omega

def InteriorProfile {r} (x : Vect r) : Prop :=
  (∀ i,x i=(r:ℝ)/(2*(r:ℝ)+1)) ∨
    ∃ (j : Vertex r) (a b : ℝ), a<z0 ∧ z0<b ∧
      x j=b ∧ (∀ i,i≠j→x i=a) ∧ a+b≤1 ∧ 2*(r:ℝ)*a+b=(r:ℝ) ∧
      ((r:ℝ)-1)/(2*(r:ℝ)-1)≤a ∧ (1:ℝ)/3≤a

theorem actual_max_profile {r} (hr : 2≤r) (P : Law r) (hp : ∀ i,0<spoke P i)
    (hm : Maximal P) : InteriorProfile (rimMass P) := by
  have hs : 1≤r := by omega
  let x := rimMass P
  have hin (i) : x i∈Ioo 0 1 := rim_inner hs P hp i
  have hLow (i j) (hi : x i≤z0) (hj : x j≤z0) : x i=x j :=
    der_low_strict.injOn ⟨(hin i).1,hi⟩ ⟨(hin j).1,hj⟩
      (stationary_at_actual_max hs P hp hm i j)
  have hsum : ∑i,x i=(r:ℝ) := total_rim_mass P
  by_cases he : ∃ j,z0<x j
  · obtain ⟨j,hj⟩ := he
    have hneq := actual_pred_ne hs j
    have hlow (i : Vertex r) (hi : i≠j) : x i≤z0 := by
      apply le_of_not_gt
      intro hh
      exact hi (at_most_one_high hs P hp hm i j hh hj)
    let a := x (pred j)
    let b := x j
    have hac : a≤z0 := hlow (pred j) hneq
    have hast : a<z0 := by
      refine lt_of_le_of_ne hac ?_
      intro hv
      have hh := der_high_strict ⟨le_rfl,z0_bounds.2⟩ ⟨hj.le,(hin j).2⟩ hj
      have hd := stationary_at_actual_max hs P hp hm (pred j) j
      change deriv phi a=deriv phi (x j) at hd
      rw [hv] at hd
      exact hh.ne hd
    have hall (i : Vertex r) (hi : i≠j) : x i=a :=
      hLow i (pred j) (hlow i hi) hac
    have hnode : a+b≤1 := by
      have h := spoke_from_rim P j
      have h0 := hp j
      change spoke P j=1-a-b at h
      linarith only [h,h0]
    have heq : 2*(r:ℝ)*a+b=(r:ℝ) := by
      have h1 : (∑i∈Finset.univ.erase j,x i)=(2*(r:ℝ))*a := by
        calc
          _ = ∑i∈Finset.univ.erase j,a :=
            Finset.sum_congr rfl fun i hi => hall i (Finset.mem_erase.mp hi).1
          _ = _ := by simp [Finset.card_erase_of_mem,Fintype.card_fin,nsmul_eq_mul]
      have h2 := Finset.sum_erase_add Finset.univ x (Finset.mem_univ j)
      rw [h1,hsum] at h2
      exact h2
    have hrR : (2:ℝ)≤r := by exact_mod_cast hr
    have hd : 0<2*(r:ℝ)-1 := by linarith only [hrR]
    have hfrac : ((r:ℝ)-1)/(2*(r:ℝ)-1)≤a := (div_le_iff₀ hd).mpr (by
      nlinarith only [heq,hnode])
    have hthird : (1:ℝ)/3≤a :=
      ((le_div_iff₀ hd).mpr (by linarith only [hrR])).trans hfrac
    exact Or.inr ⟨j,a,b,hast,hj,rfl,hall,hnode,heq,hfrac,hthird⟩
  · let a := x (zero r)
    have ha (i : Vertex r) : x i=a := hLow i (zero r)
      (le_of_not_gt fun h=>he ⟨i,h⟩) (le_of_not_gt fun h=>he ⟨zero r,h⟩)
    have heq : (2*(r:ℝ)+1)*a=r := by
      calc
        _ = ∑ _i : Vertex r,a := by simp [Fintype.card_fin,nsmul_eq_mul]
        _ = ∑ i,x i := Finset.sum_congr rfl fun i _ => (ha i).symm
        _ = r := hsum
    have hd : 0<2*(r:ℝ)+1 := by positivity
    have hratio : a=(r:ℝ)/(2*(r:ℝ)+1) :=
      (eq_div_iff hd.ne').mpr (by simpa only [mul_comm] using heq)
    exact Or.inl (fun i=>(ha i).trans hratio)

theorem actual_interior_max_nonpos {r} (hr : 2≤r) (P : Law r)
    (hp : ∀ i,0<spoke P i) (hm : Maximal P) : score (rimMass P)≤0 := by
  have hs : 1≤r := by omega
  have hrR : (2:ℝ)≤r := by exact_mod_cast hr
  have hd : 0<2*(r:ℝ)+1 := by positivity
  have hge (i : Vertex r) : (1:ℝ)/3≤rimMass P i := by
    rcases actual_max_profile hr P hp hm with h | ⟨j,a,b,_,hb,hj,ha,_,_,_,hc⟩
    · rw [h i]
      exact (le_div_iff₀ hd).mpr (by linarith only [hrR])
    · by_cases he : i=j
      · rw [he,hj]
        exact z0_bounds.1.le.trans hb.le
      · rw [ha i he]
        exact hc
  exact Finset.sum_nonpos fun i _=>phi_nonpos_from_third ⟨hge i,(rim_inner hs P hp i).2.le⟩

theorem original_L30 {r} (hr : 2≤r) (P : Law r) (hp : ∀ i,0<spoke P i) (hm : Maximal P) :
    (∀ i j,deriv phi (rimMass P i)=deriv phi (rimMass P j)) ∧
    (∀ i j,z0<rimMass P i→z0<rimMass P j→i=j) ∧
    InteriorProfile (rimMass P) ∧ score (rimMass P)≤0 :=
  ⟨stationary_at_actual_max (by omega) P hp hm,at_most_one_high (by omega) P hp hm,
    actual_max_profile hr P hp hm,actual_interior_max_nonpos hr P hp hm⟩

#print axioms pair_local_max
#print axioms stationary_at_actual_max
#print axioms at_most_one_high
#print axioms actual_max_profile
#print axioms original_L30
end
end MFS.OddWheelActualInterior

namespace MFS.OddWheelActualInterior
open MFS.OddWheelCurvature Set
/-- Export exactly the low-branch derivative lemma already used by L30. -/
theorem actual_der_low_strict : StrictAntiOn (deriv phi) (Ioc 0 z0) := der_low_strict
end MFS.OddWheelActualInterior
