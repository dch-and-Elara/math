import Network.AlignScalar
import Network.AlignSpectral

noncomputable section
namespace Network.Source
open Align Finset MeasureTheory Filter

variable {I B O : Type} [Fintype I] [Fintype B] [Fintype O]

def dot (x y : Vec I) : ℝ := ∑ i, x i*y i

private theorem dot_le_half (x y : Vec I) : dot x y ≤ (Align.sq x+Align.sq y)/2 := by
  unfold dot Align.sq
  rw [← sum_add_distrib,Finset.sum_div]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i-y i)]

private theorem abs_dot_le_half (x y : Vec I) : |dot x y| ≤ (Align.sq x+Align.sq y)/2 := by
  apply abs_le.mpr
  refine ⟨?_,dot_le_half x y⟩
  have h := dot_le_half x (-y)
  simp only [dot,Align.sq,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_sq] at h
  exact neg_le_neg_iff.mp (by simpa only [neg_neg,dot,Align.sq] using h)

private theorem sq_add_le (x y : Vec I) : Align.sq (x+y) ≤ 2*(Align.sq x+Align.sq y) := by
  unfold Align.sq
  rw [← sum_add_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => two_sq (x i) (y i)

private theorem sq_smul (c : ℝ) (x : Vec I) : Align.sq (c • x) = c^2*Align.sq x := by
  simp only [Align.sq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem dot_sub_right (x y z : Vec I) : dot x (y-z) = dot x y-dot x z := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem dot_smul_right (c : ℝ) (x y : Vec I) : dot x (c • y) = c*dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

private theorem score_eq (x y : Vec I) : score x y = dot x y-Align.sq y/2 := by
  unfold score Align.sq dot
  rw [← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring

private theorem lip_continuous {f : Vec I → Vec B} {K : ℝ} (hK : 0 ≤ K) (hf : Lip f K) : Continuous f := by
  let C := Real.toNNReal K
  apply (show LipschitzWith C f from LipschitzWith.of_dist_le_mul fun x y => ?_).continuous
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq,Real.coe_toNNReal K hK]
  exact hf x y _ dist_nonneg (fun j => by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _) i

/-- The conditional output energy is integrable, by the actual linear part
    plus the square-integrable higher-order remainder. -/
theorem integrable_variation (G : Chaos) {f : Vec I → Vec O} {K t : ℝ}
    (hK : 0 ≤ K) (hf : Lip f K) (ht : 0 < t) (ht' : t ≤ 1) (x : Vec I) :
    Integrable (fun z => Align.sq (fun j => (f (rot t x z) j-mean f t x j)/t)) (γ I) := by
  have hcont : Continuous (fun z => Align.sq (fun j => (f (rot t x z) j-mean f t x j)/t)) := by
    have hf' := lip_continuous hK hf
    unfold Align.sq rot
    fun_prop
  have hR := (G.projection _ _ hK hf t ht ht' x).2.2
  have hJ := G.linear (first f t x)
  apply ((hR.add hJ).const_mul 2).mono' hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nn _)]
  have he : (fun j => (f (rot t x z) j-mean f t x j)/t) =
      (fun j => (f (rot t x z) j-mean f t x j)/t-first f t x z j)+first f t x z := by
    funext j; simp only [Pi.add_apply,sub_add_cancel]
  exact he.symm ▸ sq_add_le _ _

set_option maxHeartbeats 1800000 in
/-- Dual test of the node coefficient outside the surviving incoming row
    space. `P` denotes the discarded directions. All dimensions are finite. -/
theorem node_alignment_dual (G : Chaos) (M : NormalMGF)
    {f : Vec I → Vec B} {g : Vec B → Vec O} {K L t η a lam : ℝ}
    (hK : 0 ≤ K) (hf : Lip f K) (hL : 0 ≤ L) (hg : Lip g L)
    (ht : 0 < t) (ht' : t ≤ 1) (hη : 0 < η) (ha : 0 < a) (hlam : 0 < lam)
    (x : Vec I) (P : Mat I I) (hp : Orth P) (T : Mat O I) (hT : Bound T 1) :
    let out := g ∘ f
    let y (z : Vec I) : Vec O := fun j => (out (rot t x z) j-mean out t x j)/t
    |avg (fun z => dot (P z) (T (y z)))| ≤
      η*(size I + size O*L^2)/2 +
        lam*(variance out t x + size O*(L*η)^2) +
        ((2*a/η^2)*(remAvg f t x + hs ((first f t x).comp P)) + size B*toll a)/lam := by
  intro out y
  have hOut : Lip out (L*K) := by
    intro u v r hr h u'
    exact (hg _ _ _ (mul_nonneg hK hr) (hf u v r hr h) u').trans_eq (by ring)
  have hi := integrable_variation G (mul_nonneg hL hK) hOut ht ht' x
  let J := first f t x
  let approxOut (q : Word B) (w : Vec I) : Vec O :=
    fun j => (g (approx (mean f t x) J t η q w) j - mean out t x j)/t
  have hcont (q : Word B) : Continuous (approxOut q) := by
    have hh := lip_continuous hL hg
    have hA : Continuous (approx (mean f t x) J t η q) := by unfold approx; fun_prop
    exact continuous_pi fun j => (((continuous_apply j).comp (hh.comp hA)).sub continuous_const).div_const _
  have hproj : Bound P 1 := by
    intro z
    have he : dot (P z) (z-P z) = 0 := by
      rw [dot_sub_right]
      have h₁ : dot (P z) z = dot z (P z) := hp.2 z z
      have h₂ : dot (P z) (P z) = dot z (P z) := by
        have hh := hp.2 z (P z)
        rw [hp.1] at hh
        exact hh
      linarith
    have hex : Align.sq z = Align.sq (P z) + Align.sq (z-P z) := by
      have hh : Align.sq z = Align.sq (P z) + Align.sq (z-P z) + 2*dot (P z) (z-P z) := by
        unfold Align.sq dot
        rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [Pi.sub_apply]
        ring
      linarith
    rw [one_pow,one_mul,hex]
    exact le_add_of_nonneg_right (sq_nn _)
  let cost (z : Vec I) :=
    lam*(η/2*(Align.sq z+ size O*L^2)) + lam^2*(Align.sq (y z)+size O*(L*η)^2) +
      (2*a/η^2)*(residual f t x z + Align.sq (J (P z))) + size B*toll a
  have hR := (G.projection _ _ hK hf t ht ht' x).2.2
  have hJ : Integrable (fun z => Align.sq (J (P z))) (γ I) := G.linear (J.comp P)
  have h1 : Integrable (fun z => lam*(η/2*(Align.sq z+size O*L^2))) (γ I) :=
    (((G.second I).1.add (integrable_const _)).const_mul _).const_mul _
  have h2 : Integrable (fun z => lam^2*(Align.sq (y z)+size O*(L*η)^2)) (γ I) :=
    (hi.add (integrable_const _)).const_mul _
  have h3 : Integrable (fun z => (2*a/η^2)*(residual f t x z+Align.sq (J (P z)))) (γ I) :=
    (hR.add hJ).const_mul _
  have hcost : Integrable cost (γ I) := ((h1.add h2).add h3).add (integrable_const _)
  have hy0 : Continuous y := by
    have h := lip_continuous (mul_nonneg hL hK) hOut
    unfold y rot
    fun_prop
  have hdot : Integrable (fun z => dot (P z) (T (y z))) (γ I) := by
    have hcont' : Continuous (fun z => dot (P z) (T (y z))) := by unfold dot; fun_prop
    apply (((G.second I).1.add hi).div_const 2).mono' hcont'.aestronglyMeasurable
    filter_upwards with z
    change ‖dot (P z) (T (y z))‖ ≤ (Align.sq z+Align.sq (y z))/2
    rw [Real.norm_eq_abs]
    refine (abs_dot_le_half _ _).trans ?_
    have hp' := hproj z
    have hT' := hT (y z)
    rw [one_pow,one_mul] at hp' hT'
    linarith
  have main (s : ℝ) (hsign : s = 1 ∨ s = -1) :
      s*avg (fun z => dot (P z) (T (y z))) ≤
        η*(size I+size O*L^2)/2 + lam*(variance out t x+size O*(L*η)^2) +
          ((2*a/η^2)*(remAvg f t x+hs ((first f t x).comp P)) + size B*toll a)/lam := by
    let test (q : Word B) (w : Vec I) : Vec I := (s*lam) • T (approxOut q w)
    have htest (q) : Continuous (test q) :=
      (continuous_const : Continuous (fun _ : Vec I => s*lam)).smul
        (T.continuous_of_finiteDimensional.comp (hcont q))
    have hi' (q) := M P LinearMap.id hp (show Bound (LinearMap.id : Mat I I) 1 from fun z => by simp)
      (test q) (htest q)
    have hs2 : s^2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
    have hgibbs := gibbs ha (fun (q : Word B) z => score (P z) (test q (z-P z)))
      (fun q => (hi' q).1) (fun q => (hi' q).2)
      (((hdot.const_mul (s*lam)).sub hcost)) (g := fun z => s*lam*dot (P z) (T (y z))-cost z) (by
        intro z
        obtain ⟨q,hq,hqwt⟩ := rounding f t η ht hη x z (P z)
        let u := approxOut q (z-P z)
        have hd (j : O) : |u j-y z j| ≤ L*η := by
          have hh := hg _ _ (t*η) (by positivity) hq j
          change |(g (approx _ _ _ _ _ _) j-mean out t x j)/t - (g (f (rot t x z)) j-mean out t x j)/t| ≤ _
          rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,div_le_iff₀ ht]
          exact hh.trans_eq (by ring)
        have hb : Align.sq (u-y z) ≤ size O*(L*η)^2 := by
          unfold Align.sq size
          have he : (Fintype.card O : ℝ)*(L*η)^2 = ∑ _ : O, (L*η)^2 := by simp [nsmul_eq_mul]
          rw [he]
          refine sum_le_sum fun j _ => ?_
          simpa only [Pi.sub_apply,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
        have hu : Align.sq u ≤ 2*(Align.sq (y z)+size O*(L*η)^2) := by
          have he := sq_add_le (u-y z) (y z)
          rw [sub_add_cancel] at he
          linarith
        have hpz : Align.sq (P z) ≤ Align.sq z := by simpa using hproj z
        have hTu : Align.sq (T u) ≤ Align.sq u := by simpa using hT u
        have hTv : Align.sq (T (u-y z)) ≤ Align.sq (u-y z) := by simpa using hT (u-y z)
        have hsigned : s*(dot (P z) (T (y z))-dot (P z) (T u)) ≤ η/2*(Align.sq z+size O*L^2) := by
          have hh := abs_dot_le_half (P z) (η⁻¹ • T (u-y z))
          rw [dot_smul_right,sq_smul,abs_mul,abs_of_pos (inv_pos.mpr hη)] at hh
          have hh' : η⁻¹^2 * Align.sq (T (u-y z)) ≤ size O * L^2 := by
            refine (mul_le_mul_of_nonneg_left (hTv.trans hb) (sq_nonneg _)).trans_eq ?_
            field_simp
          have hle : (Align.sq (P z)+η⁻¹^2*Align.sq (T (u-y z)))/2 ≤
              (Align.sq z+size O*L^2)/2 := div_le_div_of_nonneg_right (add_le_add hpz hh') (by norm_num)
          have hbound := mul_le_mul_of_nonneg_left (hh.trans hle) hη.le
          rw [← mul_assoc,mul_inv_cancel₀ hη.ne',one_mul,← mul_div_assoc] at hbound
          rw [map_sub,dot_sub_right] at hbound
          have he : η*(Align.sq z+size O*L^2)/2 = η/2*(Align.sq z+size O*L^2) := by ring
          rw [he] at hbound
          obtain ⟨hlo,hhi⟩ := abs_le.mp hbound
          rcases hsign with rfl | rfl <;> linarith only [hlo,hhi]
        have hprice : price a q ≤ (2*a/η^2)*(residual f t x z+Align.sq (J (P z)))+size B*toll a := by
          unfold price
          have hh := mul_le_mul_of_nonneg_left hqwt ha.le
          rw [← mul_assoc,show a*(2/η^2) = 2*a/η^2 by ring] at hh
          exact add_le_add hh le_rfl
        refine ⟨q,?_⟩
        rw [score_eq, show test q (z-P z) = (s*lam) • T u from rfl,dot_smul_right,sq_smul,mul_pow,hs2,one_mul]
        have hcorr := mul_le_mul_of_nonneg_left hsigned hlam.le
        have hsq := mul_le_mul_of_nonneg_left (hTu.trans hu) (sq_nonneg lam)
        dsimp only [cost]
        linarith only [hcorr,hsq,hprice])
    have heq : avg (fun z => s*lam*dot (P z) (T (y z))-cost z) =
        s*lam*avg (fun z => dot (P z) (T (y z))) -
          (lam*(η/2*(size I+size O*L^2)) + lam^2*(variance out t x+size O*(L*η)^2) +
            (2*a/η^2)*(remAvg f t x+hs (J.comp P)) + size B*toll a) := by
      unfold avg
      rw [integral_sub (hdot.const_mul _) hcost,integral_const_mul]
      congr 1
      unfold cost
      have h12 : Integrable (fun z => lam*(η/2*(Align.sq z+size O*L^2)) +
          lam^2*(Align.sq (y z)+size O*(L*η)^2)) (γ I) := h1.add h2
      have h123 : Integrable (fun z => lam*(η/2*(Align.sq z+size O*L^2)) +
          lam^2*(Align.sq (y z)+size O*(L*η)^2) +
          (2*a/η^2)*(residual f t x z+Align.sq (J (P z)))) (γ I) := h12.add h3
      rw [integral_add h123 (integrable_const _),integral_add h12 h3,
        integral_add h1 h2,integral_const_mul,integral_const_mul,
        integral_const_mul,integral_const_mul,integral_add (G.second I).1 (integrable_const _),
        integral_add hi (integrable_const _),integral_add hR hJ]
      simp only [integral_const,probReal_univ,one_smul]
      rw [show (∫ z : Vec I, Align.sq z ∂γ I) = size I from (G.second I).2]
      rfl
    rw [heq] at hgibbs
    calc
      _ ≤ (lam*(η/2*(size I+size O*L^2)) + lam^2*(variance out t x+size O*(L*η)^2) +
          (2*a/η^2)*(remAvg f t x+hs (J.comp P)) + size B*toll a)/lam := by
        apply (le_div_iff₀ hlam).mpr
        rw [mul_right_comm]
        exact sub_nonpos.mp hgibbs
      _ = _ := by field_simp; ring
  exact abs_le.mpr ⟨by simpa using neg_le_neg (main (-1) (Or.inr rfl)),by simpa using main 1 (Or.inl rfl)⟩

#print axioms Network.Source.node_alignment_dual
end Network.Source
