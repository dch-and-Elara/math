import Network.AlignScalar
import Network.AlignSpectral

noncomputable section
namespace Network.Align
open Finset MeasureTheory
open scoped Classical
variable {I B V : Type} [Fintype I] [Fintype B] {S : SideGraph V} {g : I → V}
  {c : Code S g B} {s W ε A L η K a : ℝ} {f : ℝ → ℝ} (p : Frame c s W ε) (v : V)

def guess (f : ℝ → ℝ) (η : ℝ) (q : Word B) (w : Vec I) : Vec I :=
  own g v fun i =>
    (f (c.read (approx (mean (encG c) p.t p.x) p.J p.t η q w) (raw p.t p.x w) i)
      - f (φ (base p.t p.x i))) / p.t - w i

theorem cont_guess (G : Chaos) (hc : Gain c K) (hf : Inverse A L f) (q : Word B) :
    Continuous (guess p v f η q) := by
  have hj := p.J.continuous_of_finiteDimensional
  have hφ := G.cont
  have hr : Continuous (raw p.t p.x) := by
    unfold raw rot
    fun_prop
  have hb : Continuous (approx (mean (encG c) p.t p.x) p.J p.t η q) := by
    unfold approx
    fun_prop
  have hc' : Continuous (fun w => c.read
      (approx (mean (encG c) p.t p.x) p.J p.t η q w) (raw p.t p.x w)) :=
    hc.cr.comp (hb.prodMk hr)
  have hff := hf.cont
  unfold guess
  exact (own g v).continuous_of_finiteDimensional.comp (by fun_prop)

def tail (x z : Vec I) := ∑ i, (x i ^ 2 * z i ^ 2 + z i ^ 4)
def expense (P : Mat I I) (K L A η a : ℝ) (z : Vec I) :=
  (size I * (4*L^2*(K*η)^2) + 2*size B*toll a) +
  4*L^2 * (err c (raw p.t p.x z) / p.t^2) + 4/A^2 * tail p.x z +
  (4*a/η^2) * (residual (encG c) p.t p.x z + sq (p.J (P z)))

set_option maxHeartbeats 600000 in
theorem local_error (hc : Gain c K) (hf : Inverse A L f) (hη : 0 < η)
    {P : Mat I I} (hu : (unknown S g v).comp P = P) (z : Vec I) (q : Word B)
    (hq : ∀ j, |approx (mean (encG c) p.t p.x) p.J p.t η q (z-P z) j -
      c.send (raw p.t p.x z) j| ≤ p.t*η) :
    sq (own g v (P z) - guess p v f η q (z-P z)) ≤
      size I * (4*L^2*(K*η)^2) + 4*L^2 * (err c (raw p.t p.x z) / p.t^2) +
      4/A^2 * tail p.x z := by
  let y := raw p.t p.x z
  let w := z-P z
  let b := approx (mean (encG c) p.t p.x) p.J p.t η q w
  have ht := p.pos
  have hconst (r : ℝ) : size I * r = ∑ _ : I, r := by simp [size]
  unfold err sq tail
  rw [hconst,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : g i = v
  · have hd : |c.read b (raw p.t p.x w) i - c.read (c.send y) y i| ≤ K*η*p.t := by
      rw [show K*η*p.t = K*(p.t*η) by ring]
      apply hc.dec _ _ _ _ _ _ (by positivity) hq
      intro j hj
      rw [hi] at hj
      have hw : w j = z j := by simp [w, small_side hu z j hj]
      have hraw : raw p.t p.x w j = y j := by simp [y,raw,rot,hw]
      rw [hraw,sub_self,abs_zero]
      positivity
    have hh := recover hf p.pos p.one (p.x i) (z i) _ _ _ hd
    simp only [Pi.sub_apply, guess,own,mask_apply,hi,ite_true]
    rw [show ∀ r : ℝ, P z i - (r - (z i - P z i)) = z i - r by intro; ring]
    exact hh
  · simp only [Pi.sub_apply,guess,own,mask_apply,ite_eq_right hi,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem local_price (hc : Gain c K) (hf : Inverse A L f) (hη : 0 < η) (ha : 0 < a)
    {P : Mat I I} (hu : (unknown S g v).comp P = P) (z : Vec I) :
    ∃ q, sq (own g v (P z) - guess p v f η q (z-P z)) + 2 * price a q ≤
      expense p P K L A η a z := by
  obtain ⟨q,hq,hw⟩ := rounding (encG c) p.t η p.pos hη p.x z (P z)
  have hh := local_error p v hc hf hη hu z q hq
  refine ⟨q,?_⟩
  unfold price expense
  unfold Frame.J
  simp only [div_eq_mul_inv] at hw hh ⊢
  linarith only [hh, mul_le_mul_of_nonneg_left hw ha.le]

#print axioms local_price
end Network.Align