import Tower.PairingLocalEmbedding
import Tower.PairingExceptionalValues

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites
noncomputable section

local instance graphEmbeddingPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance graphEmbeddingPrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance graphEmbeddingFieldTwo : Fact (∀ r : ℚ_[2], r^2 ≠ 13 + 0*r) := quadraticTwo
local instance graphEmbeddingField71 : Fact (∀ r : ℚ_[71], r^2 ≠ 85121 + 0*r) := quadratic71
local instance graphEmbeddingCharZeroTwo : CharZero QuadTwo := Algebra.charZero_of_charZero ℚ_[2] QuadTwo
local instance graphEmbeddingCharZero71 : CharZero Quad71 := Algebra.charZero_of_charZero ℚ_[71] Quad71
local instance graphEmbeddingBaseTwo : Algebra (completion dyadicPlace) QuadTwo := by
  change Algebra ℚ_[2] QuadTwo
  infer_instance
local instance graphEmbeddingBase71 : Algebra (completion exceptional71) Quad71 := by
  change Algebra ℚ_[71] Quad71
  infer_instance

private theorem same_bits_of_ordinate_ratio (s : PairSeed) (v : Place)
    (g : LocalGalois v) (r : completion v)
    (hr : s.localB v = algebraMap (completion v) (LocalClosure v) r * s.localA v) :
    (s.localBits v g).1 = (s.localBits v g).2 := by
  have h := congrArg (Jacobian.gal v g) hr
  rw [map_mul,(Jacobian.gal v g).commutes,s.localA_action,s.localB_action] at h
  rw [show algebraMap (completion v) (LocalClosure v) r *
      (if (s.localBits v g).1 then -s.localA v else s.localA v) =
      if (s.localBits v g).1 then -s.localB v else s.localB v by
    split <;> simp [hr,mul_neg]] at h
  have hn := s.localB_ne v
  cases ha : (s.localBits v g).1 <;> cases hb : (s.localBits v g).2 <;> simp [ha,hb] at h ⊢
  all_goals exact (hn (by first | linear_combination h / 2 | linear_combination -h / 2)).elim

theorem dyadic_same_bits (A : PairSeed.ChartArithmetic) (g : LocalGalois dyadicPlace) :
    (PairSeed.minus79.localBits dyadicPlace g).1 = (PairSeed.minus79.localBits dyadicPlace g).2 := by
  rcases dyadic_right_ratio A with h|h
  · exact same_bits_of_ordinate_ratio .minus79 dyadicPlace g (A.ratio2 : ℚ_[2]) h
  · let r : completion dyadicPlace := (A.ratio2 : ℚ_[2])
    apply same_bits_of_ordinate_ratio .minus79 dyadicPlace g (-r)
    rw [map_neg,neg_mul]
    exact h

private theorem dyadic_t_fixed (t z : QuadTwo) (h : z^2 = 64*t) (hz : star z = -z) :
    star t = t := by
  have he := congrArg star h
  have hs : star (64 : QuadTwo) = 64 := by norm_num
  rw [star_pow,hz,neg_sq,star_mul,hs,h] at he
  rw [mul_comm (star t) 64] at he
  exact (mul_left_cancel₀ (by norm_num : (64 : QuadTwo) ≠ 0) he).symm

/-- The abscissa and its conjugate, transported to the specific local
closure used by the pairing formula at 2. -/
theorem dyadic_abscissa_action (t z : QuadTwo) (ht : star t = t) (hz : star z = -z)
    (g : LocalGalois dyadicPlace) :
    (dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)).map
        (Jacobian.gal dyadicPlace g).toRingEquiv.toRingHom =
      if (PairSeed.minus79.localBits dyadicPlace g).1
      then dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)
      else dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) := by
  rw [dyadic_abscissa_map]
  change dyadicAbscissa (Jacobian.gal _ g (dyadicRootMap t))
      (Jacobian.gal _ g (dyadicRootMap z)) = _
  rw [dyadicRootMap_gal,dyadicRootMap_gal]
  split <;> simp [ht,hz,map_neg]

/-- The same comparison at 71 with the root identified with the left
ordinate, including its sign under the actual local action. -/
theorem place71_abscissa_action (z : Quad71) (hz : star z = -z)
    (g : LocalGalois exceptional71) :
    (place71Abscissa (place71RootMap z)).map (Jacobian.gal exceptional71 g).toRingEquiv.toRingHom =
      if (PairSeed.common85121.localBits exceptional71 g).1
      then place71Abscissa (-place71RootMap z)
      else place71Abscissa (place71RootMap z) := by
  rw [place71_abscissa_map]
  change place71Abscissa (Jacobian.gal _ g (place71RootMap z)) = _
  rw [place71RootMap_gal]
  split <;> simp [hz,map_neg]

theorem dyadic_local_factors :
    ∃ t z : QuadTwo, star t = t ∧ star z = -z ∧ z ≠ 0 ∧
      (dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)) *
        (dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)) =
        qpol (K:=LocalClosure dyadicPlace) g2 := by
  obtain ⟨t,z,hz,hzz,hs,h⟩ := dyadic_conjugate_chart
  refine ⟨t,z,dyadic_t_fixed t z hzz hs,hs,hz,?_⟩
  let j := dyadicRootMap.restrictScalars ℚ
  have hm := congrArg (Polynomial.map j.toRingHom) (dyadic_abscissa_product t z h)
  simp only [Polynomial.map_mul,dyadic_abscissa_map,PairSeed.map_qpol,map_neg] at hm
  exact hm

theorem place71_local_factors :
    ∃ z : Quad71, star z = -z ∧ z ≠ 0 ∧
      place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
        qpol (K:=LocalClosure exceptional71) g71 := by
  obtain ⟨z,hz,hs,h⟩ := place71_conjugate_chart
  let j := place71RootMap.restrictScalars ℚ
  have hm := congrArg (Polynomial.map j.toRingHom) (place71_abscissa_product z h)
  refine ⟨z,hs,hz,?_⟩
  simp only [Polynomial.map_mul,place71_abscissa_map,PairSeed.map_qpol,map_neg] at hm
  exact hm

theorem dyadic_eval_denominator_norm (t z : QuadTwo) (ht : star t = t) (hz : star z = -z) :
    let Q := quadratic (-30 : LocalClosure dyadicPlace) (-3)
    let W := dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)
    let W' := dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)
    let R := graphEvalInfinity (quadratic (-30 : QuadTwo) (-3)) (dyadicAbscissa t z)
    graphEvalInfinity Q W * graphEvalInfinity Q W' =
      algebraMap (completion dyadicPlace) (LocalClosure dyadicPlace) (QuadraticAlgebra.norm R) := by
  let Q := quadratic (-30 : QuadTwo) (-3)
  let W := dyadicAbscissa t z
  let W' := dyadicAbscissa t (-z)
  let R := graphEvalInfinity Q W
  let α : QuadTwo →+* QuadTwo := QuadraticAlgebra.starAlgEquiv.toRingEquiv.toRingHom
  have hα (x : QuadTwo) : α x = star x := rfl
  have hQ : Q.map α = Q := by simp [Q,quadratic,map_neg,map_ofNat]
  have hW : W.map α = W' := by
    rw [show W = dyadicAbscissa t z from rfl,dyadic_abscissa_map,hα,hα,ht,hz]
  have h : star R = graphEvalInfinity Q W' :=
    (hα R).symm.trans ((graphEvalInfinity_map α Q W).symm.trans (by rw [hQ,hW]))
  let j := dyadicRootMap.toRingHom
  have hQj : Q.map j = quadratic (-30 : LocalClosure dyadicPlace) (-3) := by
    simp [Q,quadratic,map_neg,map_ofNat]
  have hWj : W.map j = dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) :=
    dyadic_abscissa_map j t z
  have hW'j : W'.map j = dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) := by
    rw [show W' = dyadicAbscissa t (-z) from rfl,dyadic_abscissa_map,map_neg]
    rfl
  have f := graphEvalInfinity_map j Q W
  have f' := graphEvalInfinity_map j Q W'
  rw [hQj,hWj] at f
  rw [hQj,hW'j] at f'
  exact (congrArg₂ (·*·) f (f'.trans (congrArg j h.symm))).trans
    (quadratic_algHom_norm dyadicRootMap R).symm

theorem place71_eval_denominator_norm (z : Quad71) (hz : star z = -z) :
    let Q := quadratic (-22 : LocalClosure exceptional71) (-11)
    let W := place71Abscissa (place71RootMap z)
    let W' := place71Abscissa (-place71RootMap z)
    let R := graphEvalInfinity (quadratic (-22 : Quad71) (-11)) (place71Abscissa z)
    graphEvalInfinity Q W * graphEvalInfinity Q W' =
      algebraMap (completion exceptional71) (LocalClosure exceptional71) (QuadraticAlgebra.norm R) := by
  let Q := quadratic (-22 : Quad71) (-11)
  let W := place71Abscissa z
  let W' := place71Abscissa (-z)
  let R := graphEvalInfinity Q W
  let α : Quad71 →+* Quad71 := QuadraticAlgebra.starAlgEquiv.toRingEquiv.toRingHom
  have hα (x : Quad71) : α x = star x := rfl
  have hQ : Q.map α = Q := by simp [Q,quadratic,map_neg,map_ofNat]
  have hW : W.map α = W' := by
    rw [show W = place71Abscissa z from rfl,place71_abscissa_map,hα,hz]
  have h : star R = graphEvalInfinity Q W' :=
    (hα R).symm.trans ((graphEvalInfinity_map α Q W).symm.trans (by rw [hQ,hW]))
  let j := place71RootMap.toRingHom
  have hQj : Q.map j = quadratic (-22 : LocalClosure exceptional71) (-11) := by
    simp [Q,quadratic,map_neg,map_ofNat]
  have hWj : W.map j = place71Abscissa (place71RootMap z) := place71_abscissa_map j z
  have hW'j : W'.map j = place71Abscissa (-place71RootMap z) := by
    rw [show W' = place71Abscissa (-z) from rfl,place71_abscissa_map,map_neg]
    rfl
  have f := graphEvalInfinity_map j Q W
  have f' := graphEvalInfinity_map j Q W'
  rw [hQj,hWj] at f
  rw [hQj,hW'j] at f'
  exact (congrArg₂ (·*·) f (f'.trans (congrArg j h.symm))).trans
    (quadratic_algHom_norm place71RootMap R).symm

#print axioms dyadic_local_factors
#print axioms place71_local_factors
#print axioms dyadic_eval_denominator_norm
#print axioms place71_eval_denominator_norm
#print axioms dyadic_same_bits
end
end Seven.Tower.Pairing
