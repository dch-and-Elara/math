import Network.AlignScale
noncomputable section
namespace Network.Align
open MeasureTheory Finset

variable {I B V : Type} [Fintype I] [Fintype B]
/-- Coordinates are grouped by g. The second decoder argument is masked by
    the gain inequality, so every row has exactly the authorized side ports. -/
structure Code (S : SideGraph V) (g : I → V) (B : Type) where
  send : Vec I → Vec B
  read : Vec B → Vec I → Vec I
variable {S : SideGraph V} {g : I → V} (c : Code S g B)

structure Gain (K : ℝ) : Prop where
  enc : Lip c.send K
  dec : ∀ b b' x x' i (r : ℝ), 0 ≤ r → (∀ j, |b j - b' j| ≤ r) →
    (∀ j, g j ∈ S (g i) → |x j - x' j| ≤ r) →
    |c.read b x i - c.read b' x' i| ≤ K*r
  cs : Continuous c.send
  cr : Continuous (Function.uncurry c.read)

def err (x : Vec I) := sq (fun i => c.read (c.send x) x i - x i)
def mse := (∫ x, err c x ∂uniform I) / size I
def encG (x : Vec I) := c.send (φ ∘ x)
structure Frame (s W ε : ℝ) where
  t : ℝ
  pos : 0 < t
  one : t ≤ 1
  x : Vec I
  input : size I ≤ W*s
  output : size B ≤ W*s
  energy : sq x ≤ W*s
  frob : hs (first (encG c) t x) ≤ W*s
  small : remAvg (encG c) t x ≤ ε*s
  accurate : avg (fun z => err c (raw t x z)) / t^2 ≤ ε*s

omit [Fintype B] in
theorem continuous_err {K : ℝ} (h : Gain c K) : Continuous (err c) := by
  have h' : Continuous (fun x => c.read (c.send x) x) :=
    h.cr.comp (h.cs.prodMk continuous_id)
  unfold err sq
  fun_prop

def budget (C K : ℝ) := 2*C*K^2 + 2*C

theorem avg_three {u v w : Vec I → ℝ} (hu : Integrable u (γ I))
    (hv : Integrable v (γ I)) (hw : Integrable w (γ I)) (b d : ℝ) :
    avg (fun x => u x + v x / b + w x / d) = avg u + avg v / b + avg w / d := by
  unfold avg
  have hv' : Integrable (fun x => v x / b) (γ I) := hv.div_const b
  have hw' : Integrable (fun x => w x / d) (γ I) := hw.div_const d
  rw [integral_add (show Integrable (fun x => u x + v x / b) (γ I) from hu.add hv') hw',
      integral_add hu hv',integral_div,integral_div]

set_option maxHeartbeats 800000 in
theorem point (G : Chaos) {K s C : ℝ} (hK : 0 ≤ K) (hc : Gain c K) (_hs : 0 < s)
    (hI : 0 < size I) (hi : size I ≤ C*s) (hb : size B ≤ C*s)
    {m : ℕ} (hm : 0 < m) (he : mse c ≤ step m ^ 2 / m) :
    Nonempty (Frame c s (budget C K) (budget C K / m)) := by
  have hf : Lip (encG c) K := fun x y r hr hxy =>
    hc.enc _ _ _ hr fun i => (G.contraction _ _).trans (hxy i)
  obtain ⟨t,ht,h1,hsmall⟩ := good_scale G hK hf m hm
  have ht0 := (step_pos m).trans_le ht
  have hm' : 0 < (m:ℝ) := by positivity
  obtain ⟨_,hE,hav⟩ := G.transform t ht0 h1 _ (continuous_err c hc)
  obtain ⟨_,_,hp⟩ := G.parseval _ _ hK hf
  have hR := (hp _ ht0 h1).2.1
  have hmean : (∫ x, err c x ∂uniform I) / t^2 ≤ size I / m := by
    apply (div_le_iff₀ (by positivity : 0 < t^2)).mpr
    have hT : step m ^ 2 ≤ t^2 := pow_le_pow_left₀ (step_pos m).le ht _
    have hE' := (div_le_iff₀ hI).mp he
    apply hE'.trans
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (size I)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hI.le) hm'.le
  let cost := fun x : Vec I => remAvg (encG c) t x +
    avg (fun z => err c (raw t x z)) / t^2 + sq x / m
  obtain ⟨hz,hz'⟩ := G.second I
  have hint : Integrable cost (γ I) := (hR.add (hE.div_const _)).add (hz.div_const _)
  obtain ⟨x,hx⟩ := exists_le_integral hint
  change cost x ≤ avg cost at hx
  have hcst : avg cost ≤ budget C K / m * s := by
    change avg (fun x => remAvg (encG c) t x +
      avg (fun z => err c (raw t x z)) / t^2 + sq x / m) ≤ _
    rw [avg_three hR hE hz,hav,hz']
    refine (add_le_add (add_le_add hsmall hmean) le_rfl).trans ?_
    unfold budget
    field_simp
    linarith only [hi,mul_le_mul_of_nonneg_right hb (sq_nonneg K)]
  have hpt := hx.trans hcst
  have hne : 0 ≤ avg (fun z => err c (raw t x z)) / t^2 :=
    div_nonneg (avg_nn fun _ => sq_nn _) (sq_nonneg _)
  have hnr : 0 ≤ remAvg (encG c) t x := avg_nn fun _ => sq_nn _
  have hnz := div_nonneg (sq_nn x) hm'.le
  unfold cost at hpt
  have hcs : 0 ≤ C*s := hI.le.trans hi
  have hw : C*s ≤ budget C K * s := by
    unfold budget
    linarith only [hcs,mul_nonneg hcs (sq_nonneg K)]
  obtain ⟨hv,hj,_⟩ := G.poincare _ _ hK hf t ht0 h1 x
  refine ⟨⟨t,ht0,h1,x,hi.trans hw,hb.trans hw,?_,hj.trans (hv.trans ?_),?_,?_⟩⟩
  · have h : sq x / m ≤ budget C K / m * s := by linarith only [hne,hnr,hpt]
    rwa [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hm'] at h
  · unfold budget
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg K),hcs,mul_nonneg hcs (sq_nonneg K)]
  · linarith only [hne,hnz,hpt]
  · linarith only [hnr,hnz,hpt]

#print axioms point
end Network.Align