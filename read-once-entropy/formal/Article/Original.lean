import Article.Main

namespace ReadOnce
open Real Filter Set Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- The paper uses r = μ/t and s = (1-μ)/t. -/
def fee (x : ℝ) := G (2*x)
def endpointValue (r s : ℝ) :=
  (∫ x in (1/2:ℝ)..min r s, fee x/(2*x^2)) +
  fee (min r s)*(1/(2*min r s)-1/(r+s)) + G (r-s)/(r+s)

theorem integral_original (s : ℝ) :
    (∫ x in (1/2:ℝ)..s, fee x/(2*x^2)) = ∫ z in (1:ℝ)..2*s, G z/z^2 := by
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a:=(1/2:ℝ)) (b:=s) (fun z => G z/z^2) (2:ℝ)
  rw [show (2:ℝ)*(1/2)=1 by norm_num,←intervalIntegral.integral_smul] at e
  rw [←e]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [smul_eq_mul,fee]
  ring

theorem original_limit : Tendsto
    (fun s => ∫ x in (1/2:ℝ)..s, fee x/(2*x^2)) atTop (𝓝 (π^2/2)) := by
  simp_rw [integral_original]
  exact integral_limit.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)

theorem endpoint_identity {r s : ℝ} (a : 1/2 ≤ r) (b : 1/2 ≤ s) :
    endpointValue r s = P (2*r) (2*s) := by
  have h : 1 ≤ 2*min r s := by linarith [le_min a b]
  have e : min (2*r) (2*s) = 2*min r s := by
    rcases le_total r s with k|k
    · rw [min_eq_left k,min_eq_left (by linarith : 2*r ≤ 2*s)]
    · rw [min_eq_right k,min_eq_right (by linarith : 2*s ≤ 2*r)]
  rw [endpointValue,integral_original,diag_integral h,diag,P,V,terminal,time,e,
    show (2*r-2*s)/2 = r-s by ring,show 2/(2*r+2*s) = 1/(r+s) by rw [←mul_add];field_simp,fee]
  ring

theorem printed_surface {r s : ℝ} (hr : 1/2 ≤ r) (hs : 1/2 ≤ s) :
    IsGreatest {z | (r,s,z) ∈ closure triples} (endpointValue r s) ∧
    ∃ p : ℕ → Point, (∀ j, p j ∈ binaryTriples) ∧ Tendsto p atTop (𝓝 (r,s,endpointValue r s)) := by
  rw [endpoint_identity hr hs]
  exact exact_surface hr hs

theorem printed_gap {A : Cube} {f : Func A} (h : Read f) (i : A.I) (p : 0 < inf f i) :
    let r := avg f/inf f i
    let s := (1-avg f)/inf f i
    0 < (fee (max r s)-G |r-s|)/(r+s) ∧
    (fee (max r s)-G |r-s|)/(r+s) ≤ π^2/2 - loss f i/inf f i := by
  intro r s
  have a : xcoord f i = 2*r := by unfold xcoord r; ring
  have b : ycoord f i = 2*s := by unfold ycoord s; ring
  have c : inf f i = 1/(r+s) := by
    rw [←time_state p,a,b,time]; ring
  have d : G |r-s| = G (r-s) := by
    rcases le_total 0 (r-s) with k|k
    · rw [abs_of_nonneg k]
    · rw [abs_of_nonpos k,G_neg]
  have e : max (2*r) (2*s) = 2*max r s := by
    rcases le_total r s with k|k
    · rw [max_eq_right k,max_eq_right (by linarith : 2*r ≤ 2*s)]
    · rw [max_eq_left k,max_eq_left (by linarith : 2*s ≤ 2*r)]
  have q := quantitative h i p
  dsimp only at q
  rw [a,b,c,e,show (2*r-2*s)/2 = r-s by ring,←d,
    show 1/(r+s)*(G (2*max r s)-G |r-s|) = (fee (max r s)-G |r-s|)/(r+s) by unfold fee;ring] at q
  exact q
#print axioms printed_gap
#print axioms printed_surface
#print axioms original_limit
end
end ReadOnce
