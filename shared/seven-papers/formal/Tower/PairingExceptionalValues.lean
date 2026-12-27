import Tower.PairingGraphValues
import Tower.PairingExceptional

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford
noncomputable section

section Eval
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℚ K]

private theorem dyadic_resultant (r : K) (hr : 19*r^2 = 1027) :
    (quadratic (-30 : K) (-3)).resultant (qpol h2 + C r*qpol P4.V) =
      -262656*r-10621440 := by
  obtain ⟨x,y,hx,hy⟩ := exists_quadratic_points (-30 : K) (-3)
  rw [quadratic_resultant_points _ _ _ _ hx hy]
  have h (t : K) : (qpol h2 + C r*qpol P4.V).eval t = Seed.localH t+r*(72+360*t) := by
    simp [qpol,h2,P4,QPoly.eval,Polynomial.algebraMap_eq,Seed.localH]
    ring
  rw [h,h]
  exact dyadic_q_norm r x y hr (by simpa using hx) hy

private theorem place71_resultant :
    (quadratic (-22 : K) (-11)).resultant (qpol h71 + C 1*qpol P3.V) =
      -9936764928/15625 := by
  obtain ⟨x,y,hx,hy⟩ := exists_quadratic_points (-22 : K) (-11)
  rw [quadratic_resultant_points _ _ _ _ hx hy]
  have h (t : K) : (qpol h71 + C (1 : K)*qpol P3.V).eval t = Seed.P71.h t+304*t := by
    simp [qpol,h71,P3,QPoly.eval,Polynomial.algebraMap_eq,Seed.P71.h]
    ring
  rw [h,h]
  exact place71_q_norm x y (by simpa using hx) hy

/-- Dyadic nontrivial-bit value from the actual quotient function
`(Y-e h2)/W'` and from `U_Q/X²` on the local trivializer. -/
theorem dyadic_graph_value (c d c' d' e r : K) (he : e ≠ 0) (hr : 19*r^2 = 1027) :
    let Q := quadratic (-30 : K) (-3)
    let W := quadratic c d
    let W' := quadratic c' d'
    graphEvalZero Q (-(C (e*r)*qpol P4.V)) (C e*qpol h2) W' /
        (graphEvalInfinity Q W*(32/3)) =
      (-262656*r-10621440) /
        ((qpol h2 : K[X]).eval 0 ^ 2 *
          (graphEvalInfinity Q W * graphEvalInfinity Q W') * (32/3)) := by
  dsimp only
  rw [graphEval_conjugate _ _ _ _ _ _ _ _ _ _ _ he,dyadic_resultant r hr]

/-- Nontrivial-bit evaluation at 71 with the conjugate denominator
retained. The global correction for the common character is 1. -/
theorem place71_graph_value (c d c' d' e : K) (he : e ≠ 0) :
    let Q := quadratic (-22 : K) (-11)
    let W := quadratic c d
    let W' := quadratic c' d'
    graphEvalZero Q (-(C e*qpol P3.V)) (C e*qpol h71) W' / graphEvalInfinity Q W =
      (-9936764928/15625) /
        ((qpol h71 : K[X]).eval 0 ^ 2 * (graphEvalInfinity Q W * graphEvalInfinity Q W')) := by
  have h := graphEval_conjugate (-22 : K) (-11) c d c' d' e 1 1 (qpol h71) (qpol P3.V) he
  dsimp only at h ⊢
  rw [place71_resultant] at h
  simpa only [mul_one] using h

/-- For a common-character half, the two occurrences of the evaluation
of `U_Q/X²` agree over the completion. -/
theorem common_half_value (m c d e : K) (he : e ≠ 0) (hm : QPoly.eval m octic19 = 0) :
    let Q := quadratic (-22 : K) (-11)
    let W := quadratic c d
    let H := BPoly.specialize m input19.h
    graphEvalZero Q (-(C e*qpol P3.V)) (C e*H) W / graphEvalInfinity Q W =
      QPoly.eval m scalarL /
        (H.eval 0 ^ 2 * (graphEvalInfinity Q W)^2) := by
  have h := graphEval_conjugate (-22 : K) (-11) c d c d e 1 1
    (BPoly.specialize m input19.h) (qpol P3.V) he
  dsimp only at h ⊢
  rw [common_scalar_of_root m hm]
  have hs : BPoly.specialize m (BPoly.add (hExpression P1 n19) (BPoly.lift P3.V)) =
      BPoly.specialize m input19.h + qpol P3.V := by
    rw [← specialize_lift m P3.V]
    exact BPoly.eval_add ..
  rw [hs]
  have hC : (C (1 : K) : K[X]) = 1 := map_one C
  have hpoly : BPoly.specialize m input19.h + C 1*qpol P3.V =
      BPoly.specialize m input19.h + qpol P3.V := by rw [hC,one_mul]
  rw [hpoly] at h
  have h22 : QPoly.eval m [-22] = (-22 : K) := by norm_num [QPoly.eval_singleton]
  have h11 : QPoly.eval m [-11] = (-11 : K) := by norm_num [QPoly.eval_singleton]
  rw [h22,h11]
  simpa only [hC,one_mul,mul_one,pow_two] using h

end Eval

section Map
variable {K E : Type*} [Field K] [Field E]

theorem graphEvalInfinity_map (i : K →+* E) (Q W : K[X]) :
    graphEvalInfinity (Q.map i) (W.map i) = i (graphEvalInfinity Q W) := by
  unfold graphEvalInfinity
  rw [map_div₀,map_pow,natDegree_map_eq_of_injective i.injective,natDegree_map_eq_of_injective i.injective,
    resultant_map_map]
  rw [show (W.map i).eval 0 = i (W.eval 0) by simpa using eval_map_apply i W 0]

end Map

section Support
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem graph_eval_ne_of_factor {Q W W' : K[X]} {G : QPoly}
    (hW : W.Monic) (hG : W*W' = qpol G) (h₀ : (qpol (K:=K) G).eval 0 ≠ 0)
    (h : ∀ x : AlgebraicClosure K, QPoly.eval x G = 0 → aeval x Q ≠ 0) :
    graphEvalInfinity Q W ≠ 0 := by
  have hW0 : W.eval 0 ≠ 0 := by
    intro he
    apply h₀
    rw [← hG,eval_mul,he,zero_mul]
  have hcop : IsCoprime W Q := by
    apply coprime_over_closure
    intro x hx
    apply h x
    rw [← aeval_qpol (K:=K),← hG,map_mul,hx,zero_mul]
  exact div_ne_zero ((isUnit_resultant_iff_isCoprime hW).mpr hcop).ne_zero (pow_ne_zero 2 hW0)

end Support

#print axioms dyadic_graph_value
#print axioms place71_graph_value
#print axioms common_half_value
end
end Seven.Tower.Pairing
