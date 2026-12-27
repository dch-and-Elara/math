import Tower.PairingLocalEmbedding
import Tower.PairingGraphValues

namespace Seven.Tower.Pairing
open RationalSites Seven.Mumford Polynomial
noncomputable section

def locScalar (v : Place) : completion v →ₐ[ℚ] LocalClosure v :=
  IsScalarTower.toAlgHom ℚ (completion v) (LocalClosure v)

theorem local_qpoly_map (v : Place) (m : completion v) (p : QPoly) :
    locScalar v (QPoly.eval m p) = QPoly.eval (locScalar v m) p := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [QPoly.eval,map_add,map_mul,AlgHom.commutes,ih]

private theorem local_qpoly_fixed (v : Place) (g : LocalGalois v) (m : completion v) (p : QPoly) :
    Jacobian.gal v g (QPoly.eval (locScalar v m) p) = QPoly.eval (locScalar v m) p := by
  rw [← local_qpoly_map]
  exact (Jacobian.gal v g).commutes _

private theorem local_rat_fixed (v : Place) (g : LocalGalois v) (a : ℚ) :
    Jacobian.gal v g (algebraMap ℚ (LocalClosure v) a) = algebraMap ℚ (LocalClosure v) a :=
  ((Jacobian.gal v g).restrictScalars ℚ).commutes a

def traceOmega (s : PairSeed) (v : Place) (c : ℚ) : LocalClosure v :=
  s.localA v*s.localB v/algebraMap ℚ (LocalClosure v) c

private theorem traceOmega_action (s : PairSeed) (v : Place) (c : ℚ) (g : LocalGalois v) :
    Jacobian.gal v g (traceOmega s v c) =
      if swaps (s.localBits v g) then -traceOmega s v c else traceOmega s v c := by
  unfold traceOmega
  rw [map_div₀,map_mul,s.localA_action,s.localB_action,local_rat_fixed]
  obtain ⟨a,b⟩ := s.localBits v g
  cases a <;> cases b <;> simp [swaps,neg_mul,mul_neg,neg_div]

private theorem traceA_sq (s : PairSeed) (v : Place) (P : ScalarInput) (c : ℚ)
    (h : s.a = c*P.a) :
    (s.localA v)^2 = algebraMap ℚ (LocalClosure v) c * algebraMap ℚ (LocalClosure v) P.a := by
  rw [s.localA_square,← IsScalarTower.algebraMap_apply,h,map_mul]

private theorem traceB_sq (s : PairSeed) (v : Place) (P : ScalarInput) (c : ℚ)
    (h : s.b = c*P.b) :
    (s.localB v)^2 = algebraMap ℚ (LocalClosure v) c * algebraMap ℚ (LocalClosure v) P.b := by
  rw [PairSeed.localB,s.localB_root,← IsScalarTower.algebraMap_apply,h,map_mul]

private theorem traceOmega_sq (s : PairSeed) (v : Place) (P : ScalarInput) (c : ℚ)
    (hc : c ≠ 0) (ha : s.a = c*P.a) (hb : s.b = c*P.b) :
    (traceOmega s v c)^2 = algebraMap ℚ (LocalClosure v) (P.a*P.b) := by
  unfold traceOmega
  rw [div_pow,mul_pow,traceA_sq s v P c ha,traceB_sq s v P c hb,map_mul]
  apply (div_eq_iff (pow_ne_zero 2 ((_root_.map_ne_zero (algebraMap ℚ (LocalClosure v))).mpr hc))).2
  ring

def traceCorrection (s : PairSeed) (v : Place) (P : ScalarInput) (c : ℚ) (bar : Bool) :
    LocalClosure v := algebraMap ℚ _ P.z0 +
      (if bar then -traceOmega s v c else traceOmega s v c) * algebraMap ℚ _ P.z1

def traceGraphCochain (s : PairSeed) (v : Place) (P : ScalarInput) (c : ℚ) (m : completion v) :
    LocalTwoCochain v :=
  let M := locScalar v m
  let U := BPoly.specialize M P.otherU
  let W := halfAbscissa P M
  let H := halfOrdinate P M (s.localA v)
  let J := C (s.localB v)*BPoly.specialize M P.otherV
  fun g h => halfCups (graphEvalZero U J H W) (graphEvalZero U (-J) H W)
    (graphEvalInfinity U W) (traceCorrection s v P c false) (traceCorrection s v P c true)
    (s.localBits v g) (s.localBits v h)

/-- From the AP representative formed by the two graph evaluations, compute
the cyclic class. The input `raw` is the cochain with untransformed
function evaluations, whereas the trace and all scalar norm comparisons
are proved here from the octic certificate. -/
theorem LocalBrauerComparison.from_graph_trace {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (s : PairSeed) (L : LocalSymbol) (hd : L.radicand ≠ 0) (hn : L.parameter ≠ 0)
    (hr : L.radicand = algebraMap ℚ (completion L.place) s.b)
    (P : ScalarInput) (T : ScalarData) (hP : ScalarChecks P T)
    (c : ℚ) (hc : c ≠ 0) (ha : s.a = c*P.a) (hb : s.b = c*P.b)
    (m : completion L.place) (hm : QPoly.eval m P.D = 0)
    (hparam : L.parameter = QPoly.eval m T.Cvalue)
    (u : B.Br L.place) (raw : F.represents L.place (traceGraphCochain s L.place P c m) u) :
    u = B.symbol L hd hn := by
  let v := L.place
  let M := locScalar v m
  let e := s.localA v
  let w := s.localB v
  let Δ := traceOmega s v c
  let c' := algebraMap ℚ (LocalClosure v) c
  have hm' : QPoly.eval M P.D = 0 := by rw [← local_qpoly_map,hm,map_zero]
  have hs := hP.sound M hm'
  have hc' : c' ≠ 0 := (_root_.map_ne_zero _).mpr hc
  let k0 := QPoly.eval M T.k0
  let k1 := QPoly.eval M T.k1
  let z0 := algebraMap ℚ (LocalClosure v) P.z0
  let z1 := algebraMap ℚ (LocalClosure v) P.z1
  have hplus := half_eval_zero hs hc' (traceA_sq s v P c ha) (traceB_sq s v P c hb)
  have hminus := half_eval_zero hs hc' (traceA_sq s v P c ha)
    (show (-w)^2 = c' * algebraMap ℚ (LocalClosure v) P.b by
      rw [neg_sq]; exact traceB_sq s v P c hb)
  have hR := half_eval_infinity hs
  have hval : traceGraphCochain s v P c m = fun g h =>
      halfCups (k0+Δ*k1) (k0-Δ*k1) (QPoly.eval M T.T) (z0+Δ*z1) (z0-Δ*z1)
        (s.localBits v g) (s.localBits v h) := by
    funext g h
    unfold traceGraphCochain
    rw [hplus,hR,← show C (-w)*BPoly.specialize M P.otherV = -(C w*BPoly.specialize M P.otherV) by
      simp [map_neg,neg_mul], hminus]
    simp [traceCorrection,k0,k1,Δ,traceOmega,z0,z1,c',e,w,sub_eq_add_neg, mul_neg, neg_div, neg_mul]
  have hΔ := traceOmega_sq s v P c hc ha hb
  have hκ : algebraMap ℚ (LocalClosure v) P.kap ≠ 0 := (_root_.map_ne_zero _).mpr hs.kap_ne_zero
  have hK : (k0+Δ*k1)*(k0-Δ*k1) = algebraMap ℚ (LocalClosure v) P.kap := by
    calc
      _ = k0^2-Δ^2*k1^2 := by ring
      _ = _ := by rw [hΔ]; exact hs.traceNorm
  have hZ : (z0+Δ*z1)*(z0-Δ*z1) = algebraMap ℚ (LocalClosure v) P.kap := by
    calc
      _ = z0^2-Δ^2*z1^2 := by ring
      _ = _ := by rw [hΔ]; simp only [ScalarInput.kap,map_sub,map_mul,map_pow,z0,z1]
  have hC : algebraMap (completion v) (LocalClosure v) L.parameter =
      (1+(k0+Δ*k1)/(z0+Δ*z1))*(1+(k0-Δ*k1)/(z0-Δ*z1))/QPoly.eval M T.T := by
    rw [hparam]
    exact (local_qpoly_map v m T.Cvalue).trans (trace_of_scalar_relations hs hΔ)
  have haction (g : LocalGalois v) :
      Jacobian.gal v g ((k0+Δ*k1)/(z0+Δ*z1)) =
        if swaps (s.localBits v g) then (k0-Δ*k1)/(z0-Δ*z1) else (k0+Δ*k1)/(z0+Δ*z1) := by
    simp only [map_div₀,map_add,map_mul,traceOmega_action,
      local_qpoly_fixed,local_rat_fixed,k0,k1,z0,z1,Δ,M]
    split <;> simp [sub_eq_add_neg]
  rw [hval] at raw
  have hroot : w^2 = algebraMap (completion v) (LocalClosure v) L.radicand := by
    rw [hr]
    exact s.localB_root v
  exact F.from_half_cups L hd hn w hroot
    (s.localBits v) (s.localBits_lc v) (s.localBits_mul v) (s.localB_bit v)
    _ _ _ _ _ (left_ne_zero_of_mul (hK.trans_ne hκ)) hs.tUnit.ne_zero
    (left_ne_zero_of_mul (hZ.trans_ne hκ)) (right_ne_zero_of_mul (hZ.trans_ne hκ))
    (hK.trans hZ.symm) hC haction u raw

#print axioms LocalBrauerComparison.from_graph_trace

end
end Seven.Tower.Pairing
