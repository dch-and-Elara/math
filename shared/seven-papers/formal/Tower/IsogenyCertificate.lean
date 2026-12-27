import Tower.IsogenyGeometry

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Richelot Seven.Tower.Primes.Data Polynomial
noncomputable section

def model : Side → OddModel
  | .J => source
  | .B => target

theorem eval_model (a : Side) (x : L) : ((model a).polynomial L).eval x = x * a.quartic x := by
  cases a <;> simp [model,source,target,Jacobian.curve,Pairing.neighborPolynomial,Side.quartic]

def rootData (a : Side) : QuarticRoots (model a) (K a) where
  label := labels a
  theta := theta a
  distinct i j h := by
    apply (labels a).injective
    let B := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ (theta a)) (theta_generates a)
    exact B.algHom_ext h
  nonzero i := (_root_.map_ne_zero (labels a i)).mpr (theta_ne_zero a)
  root i := by
    have h : a.quartic (theta a) = 0 := by cases a <;> decide +kernel
    have e := congrArg (labels a i) h
    rw [eval_model]
    have hr : a.quartic (labels a i (theta a)) = 0 := by
      cases a <;> simpa [Side.quartic,map_ofNat] using e
    rw [hr,mul_zero]
  rational := by rw [eval_model,zero_mul]

/-- Common leading coefficient −3, obtained by scaling the two conjugate
factors by −3. The resulting sextic has been scaled by the rational square 9. -/
def factors (s : L) : Fin 3 → L[X] :=
  ![C (-3)*(X^2-4),C (-3)*(X^2+X-1+C (2*s/3)),C (-3)*(X^2+X-1-C (2*s/3))]

def sourceFrame : Frame :=
  ⟨2,2,-1,1,-12,by norm_num,by norm_num⟩

def targetFrame : Frame :=
  ⟨-1/6,-1/2,0,1,-1/1296,by norm_num,by norm_num⟩

private theorem det_factors (s : L) : splitDet (factors s) = 9 * determinant 1 s := by
  change (Matrix.of (fun i j : Fin 3 => (factors s i).coeff j.val)).det = _
  rw [Matrix.det_fin_three,det_formula]
  norm_num [factors,Matrix.of_apply,coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C,
    coeff_one,Richelot.delta]
  ring

private theorem factor_eval (s u : L) :
    (factors s 0).eval u = first 1 u ∧
    (factors s 1).eval u = -3 * second s u ∧
    (factors s 2).eval u = -3 * second (-s) u := by
  simp [factors,first,second]; ring

private theorem bracket_eval (s u : L) :
    (cyclicBrackets (factors s) 0).eval u =
      9 * Richelot.bracket (second s u) (2*u+1) (second (-s) u) (2*u+1) ∧
    (cyclicBrackets (factors s) 1).eval u =
      -3 * Richelot.bracket (first 1 u) (-6*u) (second s u) (2*u+1) ∧
    (cyclicBrackets (factors s) 2).eval u =
      -3 * Richelot.bracket (second (-s) u) (2*u+1) (first 1 u) (-6*u) := by
  refine ⟨?_,?_,?_⟩ <;>
    simp [cyclicBrackets, factors, bracketPoly, derivative_mul,
      derivative_add, derivative_sub, first, second, Richelot.bracket] <;> ring

private theorem source_eq (x : L) (hx : sourceFrame.den x ≠ 0) :
    (sourceFrame.multiplier x)^2 * (source.polynomial L).eval x =
      ∏ i : Fin 3, (factors pairRoot i).eval (sourceFrame.x x) := by
  have hx' : 1-x ≠ 0 := by
    simpa [Frame.den,sourceFrame,sub_eq_add_neg,add_comm] using hx
  have ha : sourceFrame.x x = 2*(1+x)/(1-x) := by
    simp [Frame.x,Frame.den,sourceFrame,sub_eq_add_neg,add_comm]
    ring
  have hm : sourceFrame.multiplier x = -12/(1-x)^3 := by
    simp [Frame.multiplier,Frame.den,sourceFrame,sub_eq_add_neg,add_comm]
  rw [ha,hm,Fin.prod_univ_three]
  obtain ⟨h0,h1,h2⟩ := factor_eval pairRoot (2*(1+x)/(1-x))
  rw [h0,h1,h2]
  have h := split (1:L) pairRoot (2*(1+x)/(1-x)) pairRoot_sq
  have go := original_change x (fun he => hx' (by rw [he,sub_self]))
  rw [show (source.polynomial L).eval x = original x by
    simpa [model,Side.quartic,original] using eval_model .J x]
  rw [show first 1 (2*(1+x)/(1-x)) * (-3 * second pairRoot (2*(1+x)/(1-x))) *
      (-3 * second (-pairRoot) (2*(1+x)/(1-x))) =
      9 * (first 1 (2*(1+x)/(1-x)) * second pairRoot (2*(1+x)/(1-x)) *
        second (-pairRoot) (2*(1+x)/(1-x))) by ring,h,one_mul]
  apply mul_right_cancel₀ (pow_ne_zero 6 hx')
  calc
    _ = 144 * original x := by field_simp [hx']; ring
    _ = _ := by rw [mul_assoc,go]; ring

private theorem target_x (x : L) : targetFrame.x x = -(x+3)/6 := by
  simp [Frame.x,Frame.den,targetFrame]
  ring

private theorem target_eq (x : L) :
    (targetFrame.multiplier x)^2 * (target.polynomial L).eval x =
      (∏ i : Fin 3, (cyclicBrackets (factors pairRoot) i).eval (targetFrame.x x)) /
        ((3:L) * splitDet (factors pairRoot) ^ 3) := by
  let u := -(x+3)/6
  have hx : -3*(2*u+1) = x := by dsimp [u]; ring
  have hx' : (target.polynomial L).eval x = neighbor (-3*(2*u+1)) := by
    rw [hx]
    simpa [model,Side.quartic,neighbor] using eval_model .B x
  have hm : targetFrame.multiplier x = (-1/1296 : L) := by
    norm_num [Frame.multiplier,Frame.den,targetFrame]
  rw [target_x,hm,hx',det_factors,Fin.prod_univ_three]
  obtain ⟨h0,h1,h2⟩ := bracket_eval pairRoot u
  change _ = _ / _
  rw [h0,h1,h2]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _
    (mul_ne_zero (by norm_num) (det_ne 1 pairRoot one_ne_zero pairRoot_sq))))]
  have h := bracket_identity (1:L) pairRoot u pairRoot_sq
  unfold product at h
  norm_num only [one_mul] at h
  linear_combination -1/2304 * h

private theorem blockSource (i : PairIndex) :
    sourceFrame.den ((labels .J) i (theta .J)) ≠ 0 ∧
    (factors pairRoot (block i.1)).eval (sourceFrame.x ((labels .J) i (theta .J))) = 0 := by
  obtain ⟨p,q⟩ := i
  let x := labels .J (p,q) (theta .J)
  have hx : x ≠ 1 := by
    intro h
    apply pair_one_ne .J
    apply (labels .J (p,q)).injective
    simpa using h
  have hden : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  refine ⟨by simpa [Frame.den,sourceFrame,sub_eq_add_neg,add_comm] using hden,?_⟩
  have harg : sourceFrame.x x = 2*(1+x)/(1-x) := by
    simp [Frame.x,Frame.den,sourceFrame,sub_eq_add_neg,add_comm]
    ring
  have he := embedding_pair .J p q
  have hh := source_pair (s:=if p then -pairRoot else pairRoot) (x:=x)
    (by cases p <;> simp [pairRoot_sq]) hx
  have h0 : second (if p then -pairRoot else pairRoot) (sourceFrame.x x) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hden)
    rw [harg,hh]
    change pairQuadratic _ _ x = 0 at he
    rw [he,mul_zero]
  have ⟨_,hp,hn⟩ := factor_eval pairRoot (sourceFrame.x x)
  change (factors pairRoot (block p)).eval (sourceFrame.x x) = 0
  cases p
  · change (factors pairRoot 1).eval (sourceFrame.x x) = 0
    rw [hp,show second pairRoot (sourceFrame.x x) = 0 from h0,mul_zero]
  · change (factors pairRoot 2).eval (sourceFrame.x x) = 0
    rw [hn,show second (-pairRoot) (sourceFrame.x x) = 0 from h0,mul_zero]

private theorem blockTarget (i : PairIndex) :
    targetFrame.den ((labels .B) i (theta .B)) ≠ 0 ∧
    (cyclicBrackets (factors pairRoot) (block i.1)).eval (targetFrame.x ((labels .B) i (theta .B))) = 0 := by
  let x := labels .B i (theta .B)
  let u := targetFrame.x x
  have hx : -3*(2*u+1) = x := by dsimp [u]; rw [target_x]; ring
  have he := embedding_pair .B i.1 i.2
  change pairQuadratic _ _ x = 0 at he
  have h := target_pair (1:L) (if i.1 then -pairRoot else pairRoot) u
  rw [hx,he,mul_zero] at h
  have hz := (mul_eq_zero.mp h).resolve_left (by norm_num)
  have ⟨_,hp,hn⟩ := bracket_eval pairRoot u
  refine ⟨by norm_num [targetFrame,Frame.den],?_⟩
  obtain ⟨p,q⟩ := i
  cases p
  · change (cyclicBrackets (factors pairRoot) 1).eval u = 0
    rw [hp]
    simp only [Bool.false_eq_true,ite_false,mul_one] at hz
    rw [hz,mul_zero]
  · change (cyclicBrackets (factors pairRoot) 2).eval u = 0
    rw [hn]
    unfold Richelot.bracket at hz ⊢
    simp only [ite_true] at hz
    linear_combination 3 * hz

def concreteCertificate : Certificate source target (rootData .J) (rootData .B) where
  disc := 3
  disc_ns := by decide +kernel
  radical := pairRoot
  radical_sq := by simpa using pairRoot_sq
  factors := factors pairRoot
  leading := ⟨-3,by norm_num,fun i => by
    fin_cases i <;> constructor
    all_goals norm_num [factors,coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C,
      coeff_one] <;> first | compute_degree! | ring⟩
  determinant := by
    rw [det_factors]
    exact mul_ne_zero (by norm_num) (det_ne 1 pairRoot one_ne_zero pairRoot_sq)
  stable₀ g := by simp [factors,map_ofNat]
  stablePair g p := by
    classical
    have hs : (g pairRoot)^2 = pairRoot^2 := by rw [← map_pow,pairRoot_sq,map_ofNat]
    by_cases h : g pairRoot = pairRoot
    · cases p <;> simp [block,factors,h,map_div₀,map_ofNat]
    · have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left h
      have hC : C (pairRoot * (-2/3)) = -C (pairRoot * (2/3)) := by
        rw [← map_neg]
        congr 1
        ring
      cases p <;> simp [block,factors,hn,Ne.symm pairRoot_ne_neg,map_div₀,map_ofNat] <;>
        ring_nf <;> rw [hC] <;> ring
  sourceFrame := sourceFrame
  targetFrame := targetFrame
  source_eq := source_eq
  target_eq x _ := target_eq x
  sourceBranches := blockSource
  targetBranches := blockTarget

def concreteGeometry (H : RichelotTheorem) : Realization source target (rootData .J) (rootData .B) :=
  Classical.choice (H source target (rootData .J) (rootData .B) concreteCertificate)

end
end Seven.Tower.Isogeny
