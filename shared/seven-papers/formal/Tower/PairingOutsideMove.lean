import Tower.PairingGoodModel
import Tower.PairingGoodMoving
import Tower.PairingGoodQuadratic
import Tower.PairingPrincipalFunctions

/-! Specialization of the moving argument to the four actual pairs of
source graphs. The geometric inputs below are for arbitrary odd models. -/
namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford
noncomputable section

section Charts
variable {K E R k D J F : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
  [CommRing R] [Field k] [AddCommGroup D] [AddCommGroup J] [CommGroup F]

/-- Chart comparison for a smooth proper odd model. `affineDiv` sends
a nonzero affine ideal to its effective horizontal divisor on the
generic fibre. The degree of a monic graph is the rank of its abscissa
algebra. The pole divisor of a polynomial in `x` is twice its degree
at infinity. The reduction rule is specialization in the affine chart. -/
structure GoodAffineCharts (M : GoodDivisorModel D J (Option (k × k)) F)
    (d : K) (emb : K →ₐ[ℚ] E) (i : R →+* E) (ρ : R →+* k) where
  affineDiv : Ideal (Neighbor d) → D
  mul_ideal : ∀ I J : Ideal (Neighbor d), I ≠ ⊥ → J ≠ ⊥ →
    affineDiv (I*J) = affineDiv I + affineDiv J
  FunctionField : Type
  [functionField : Field FunctionField]
  pullbackX : K[X] →+* FunctionField
  functions : F →* FunctionFieldˣ
  functions_injective : Function.Injective functions
  polynomial : K[X] → F
  polynomial_value : ∀ f : K[X], f ≠ 0 → (functions (polynomial f) : FunctionField) = pullbackX f
  div_polynomial : ∀ f : K[X], f ≠ 0 → M.div (Additive.ofMul (polynomial f)) =
    affineDiv (Ideal.span {coordC d f}) - (2*f.natDegree) • M.infinity
  degree_graph : ∀ U H : K[X], U.Monic → U ∣ neighborPolynomial d-H^2 →
    M.deg (affineDiv (curveGraph d U H)) = U.natDegree
  reduction_graph : ∀ (U H : K[X]) (B : Set (Option (k × k))),
    U.Monic → U ∣ neighborPolynomial d-H^2 →
    (∀ x y : E, ((U.map emb.toRingHom).eval x = 0) →
      y^2 = emb d * curveF x → y = (H.map emb.toRingHom).eval x →
      ∃ a b : R, i a = x ∧ i b = y ∧ some (ρ a,ρ b) ∈ B) →
    M.reduction (affineDiv (curveGraph d U H)) ⊆ B
  infinity_reduction : M.redInfinity = none

attribute [instance] GoodAffineCharts.functionField

variable {M : GoodDivisorModel D J (Option (k × k)) F} {d : K}
  {emb : K →ₐ[ℚ] E} {i : R →+* E} {ρ : R →+* k}

namespace GoodAffineCharts

omit [Algebra ℚ K] in
theorem graph_ne_bot {U H : K[X]} (hU : U ≠ 0) : curveGraph d U H ≠ ⊥ := by
  intro h
  have he : coordC d U ∈ curveGraph d U H := Ideal.subset_span (by simp)
  rw [h,Ideal.mem_bot] at he
  exact hU (congrArg QuadraticAlgebra.re he)

theorem graph_opposite_div (A : GoodAffineCharts M d emb i ρ) {U H : K[X]} (hU : U ≠ 0)
    (h : curveGraph d U H * curveGraph d U (-H) = Ideal.span {coordC d U}) :
    M.div (Additive.ofMul (A.polynomial U)) =
      A.affineDiv (curveGraph d U H) + A.affineDiv (curveGraph d U (-H)) -
      (2*U.natDegree) • M.infinity := by
  rw [A.div_polynomial _ hU,← h,A.mul_ideal _ _ (graph_ne_bot hU) (graph_ne_bot hU)]

end GoodAffineCharts
end Charts

namespace PairSeed
variable {K E : Type} {k D J F : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
  [Field k] [AddCommGroup D] [AddCommGroup J] [CommGroup F]

theorem source_monic_deg (s : PairSeed) (right : Bool) :
    (qpol (K:=K) (s.source right).U).Monic ∧ (qpol (K:=K) (s.source right).U).natDegree = 2 := by
  have h (a b : ℚ) : (qpol (K:=K) [b,a,1]).Monic ∧ (qpol (K:=K) [b,a,1]).natDegree = 2 := by
    have e : qpol (K:=K) [b,a,1] = quadratic (algebraMap ℚ K a) (algebraMap ℚ K b) := by
      simp [qpol,QPoly.eval,quadratic,IsScalarTower.algebraMap_apply ℚ K K[X],Polynomial.algebraMap_eq]
      ring
    rw [e]
    exact ⟨quadratic_monic _ _,by unfold quadratic; compute_degree!⟩
  cases s <;> cases right <;> apply h

section AtPrime
variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] E] [Algebra (ZMod p) k]
  {M : GoodDivisorModel D J (Option (k × k)) F} {emb : K →ₐ[ℚ] E}
  {ρ : integralClosure ℤ_[p] E →+* k}

abbrev SeedCharts (s : PairSeed) :=
  GoodAffineCharts M (algebraMap ℚ K s.twist) emb (algebraMap (integralClosure ℤ_[p] E) E) ρ

variable (s : PairSeed) (A : s.SeedCharts (M:=M) (emb:=emb) (ρ:=ρ))

def affineSource (right : Bool) (e : K) : D := A.affineDiv (s.sourceIdeal right e)

def affineZero : D := A.affineDiv (curveGraph (algebraMap ℚ K s.twist) X 0)

def leftDivisor (e : K) : D := s.affineSource A false e - 2 • M.infinity

def rightDivisor (e : K) : D := s.affineSource A true e - 2 • s.affineZero A

def rightFunction : F := A.polynomial (qpol s.right.U) / A.polynomial (X^2)

omit [Algebra (ZMod p) k] in
theorem rightFunction_value :
    (A.functions (s.rightFunction A) : A.FunctionField) =
      A.pullbackX (qpol s.right.U) / (A.pullbackX X)^2 := by
  simp only [rightFunction,_root_.map_div,Units.val_div_eq_div_val]
  have hQ : (qpol (K:=K) s.right.U) ≠ 0 := (s.source_monic_deg (K:=K) true).1.ne_zero
  rw [A.polynomial_value _ hQ,
    A.polynomial_value _ (pow_ne_zero _ X_ne_zero),map_pow]

omit [Algebra (ZMod p) k] in
theorem affineSource_degree (right : Bool) (e : K) (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    M.deg (s.affineSource A right e) = 2 := by
  change M.deg (A.affineDiv (curveGraph _ _ _)) = 2
  rw [A.degree_graph _ _ (s.source_monic_deg (K:=K) right).1 (s.source_abscissa_dvd right e he),
    (s.source_monic_deg (K:=K) right).2]
  rfl

theorem x_div_curve : (X : K[X]) ∣ neighborPolynomial (algebraMap ℚ K s.twist) - (0 : K[X])^2 := by
  refine ⟨C (algebraMap ℚ K s.twist)*(X^4-60*X^3+798*X^2-3852*X+297),?_⟩
  simp [neighborPolynomial,pow_two]
  ring

omit [Algebra (ZMod p) k] in
theorem affineZero_degree : M.deg (s.affineZero A) = 1 := by
  change M.deg (A.affineDiv (curveGraph _ X 0)) = 1
  simp [A.degree_graph X 0 monic_X (s.x_div_curve (K:=K))]

omit [Algebra (ZMod p) k] in
theorem leftDivisor_degree (e : K) (he : e^2 = algebraMap ℚ K s.a) :
    M.deg (s.leftDivisor A e) = 0 := by
  simp [leftDivisor,s.affineSource_degree A false e he,M.infinity_deg]

omit [Algebra (ZMod p) k] in
theorem rightDivisor_degree (e : K) (he : e^2 = algebraMap ℚ K s.b) :
    M.deg (s.rightDivisor A e) = 0 := by
  simp [rightDivisor,s.affineSource_degree A true e he,s.affineZero_degree A]

omit [Algebra (ZMod p) k] in
/-- The divisor with the right branch base point gives the same class
as the affine-ideal identification based at infinity. -/
theorem rightDivisor_base_class (e : K) : M.pic (s.rightDivisor A e) =
    M.pic (s.affineSource A true e-2 • M.infinity) := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let d := algebraMap ℚ K s.twist
  have hd : d ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ K)).mpr s.twist_ne
  have h := A.div_polynomial X X_ne_zero
  have hn := GoodAffineCharts.graph_ne_bot (d:=d) (H:=0) X_ne_zero
  rw [← branch_at_zero hd,pow_two,A.mul_ideal _ _ hn hn,natDegree_X,mul_one,← two_nsmul] at h
  change M.div (Additive.ofMul (A.polynomial X)) = 2 • s.affineZero A - 2 • M.infinity at h
  have hPic := M.principal_class (Additive.ofMul (A.polynomial X))
  rw [h,map_sub,sub_eq_zero] at hPic
  rw [rightDivisor,map_sub,map_sub,hPic]

omit [Algebra (ZMod p) k] in
/-- The affine identity extends the actual function `U_Q/x²` across
infinity. Both numerator and denominator have pole order four there. -/
theorem div_rightFunction (e : K) (he : e^2 = algebraMap ℚ K s.b) :
    M.div (Additive.ofMul (s.rightFunction A)) = s.rightDivisor A e + s.rightDivisor A (-e) := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let d := algebraMap ℚ K s.twist
  let Q := qpol (K:=K) s.right.U
  have hQ : Q.Monic ∧ Q.natDegree = 2 := s.source_monic_deg (K:=K) true
  have hneg : -(s.ordinate true e) = s.ordinate true (-e) := by simp [ordinate,neg_mul,map_neg]
  have hOpp : curveGraph d Q (s.ordinate true e) * curveGraph d Q (-(s.ordinate true e)) =
      Ideal.span {coordC d Q} := by
    rw [hneg]
    exact s.source_graph_opposite true e he
  have h₁ := A.graph_opposite_div hQ.1.ne_zero hOpp
  change M.div (Additive.ofMul (A.polynomial Q)) =
    s.affineSource A true e + A.affineDiv (curveGraph d Q (-(s.ordinate true e))) - _ at h₁
  rw [hneg,hQ.2] at h₁
  have h₂ : M.div (Additive.ofMul (A.polynomial (X^2))) =
      (s.affineZero A + s.affineZero A) + (s.affineZero A + s.affineZero A) - 4 • M.infinity := by
    have hd : d ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ K)).mpr s.twist_ne
    let : NeZero d := ⟨hd⟩
    have hX : Ideal.span {coordC d (X^2)} = (curveGraph d X 0)^4 := by
      rw [map_pow,pow_two (coordC d X),← Ideal.span_singleton_mul_span_singleton,
        ← pow_two (Ideal.span {coordC d X}),← branch_at_zero hd,← pow_mul]
    have hb : curveGraph d X 0 ≠ ⊥ := GoodAffineCharts.graph_ne_bot X_ne_zero
    rw [A.div_polynomial _ (pow_ne_zero _ X_ne_zero),hX,natDegree_pow,natDegree_X]
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_two ((curveGraph d X 0)^2)]
    rw [A.mul_ideal _ _ (pow_ne_zero _ hb) (pow_ne_zero _ hb),pow_two,A.mul_ideal _ _ hb hb]
    rfl
  change M.div (Additive.ofMul (A.polynomial Q) - Additive.ofMul (A.polynomial (X^2))) = _
  rw [map_sub,h₁,h₂]
  change (s.affineSource A true e + s.affineSource A true (-e) - _) - _ = _
  simp only [rightDivisor,show (2*2:ℕ) = 4 by decide,show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]
  abel

omit [Algebra (ZMod p) k] in
theorem affineSource_reduction (ho : ¬ p ∣ s.supportProduct) (right : Bool) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) (d₀ : ℤ_[p])
    (hd : algebraMap ℤ_[p] E d₀ = algebraMap ℚ E s.twist) :
    M.reduction (s.affineSource A right e) ⊆
      some '' s.reducedSource right (ρ (algebraMap ℤ_[p] _ d₀)) := by
  refine A.reduction_graph _ _ _ (s.source_monic_deg (K:=K) right).1
    (s.source_abscissa_dvd right e he) ?_
  intro x y hx hy _
  rw [map_qpol emb] at hx
  change aeval (R := E) x (qpol _) = 0 at hx
  rw [aeval_qpol] at hx
  rw [emb.commutes,← hd] at hy
  obtain ⟨a,b,ha,hb,h⟩ := s.reducedSource_integral ho right ρ d₀ x y hx hy
  exact ⟨a,b,ha,hb,⟨_,h,rfl⟩⟩

omit [Algebra (ZMod p) k] in
theorem affineZero_reduction : M.reduction (s.affineZero A) ⊆ {some (0,0)} := by
  refine A.reduction_graph _ _ _ monic_X (s.x_div_curve (K:=K)) ?_
  intro x y hx _ hy
  rw [Polynomial.map_X,eval_X] at hx
  rw [Polynomial.map_zero,eval_zero] at hy
  exact ⟨0,0,by simp [hx],by simp [hy],by simp⟩

theorem leftDivisor_avoids (ho : ¬ p ∣ s.supportProduct) (e : K)
    (he : e^2 = algebraMap ℚ K s.a) (d₀ : ℤ_[p])
    (hd : algebraMap ℤ_[p] E d₀ = algebraMap ℚ E s.twist) :
    M.Avoids (s.leftDivisor A e) (s.goodForbidden (ρ (algebraMap ℤ_[p] _ d₀))) := by
  exact M.avoids_sub ((s.goodForbidden_left ho _).mono_left (s.affineSource_reduction A ho false e he d₀ hd))
    (M.avoids_infinity_nsmul (A.infinity_reduction ▸ s.goodForbidden_infinity _) 2)

omit [Algebra (ZMod p) k] in
theorem rightDivisor_reduction (ho : ¬ p ∣ s.supportProduct) (e : K)
    (he : e^2 = algebraMap ℚ K s.b) (d₀ : ℤ_[p])
    (hd : algebraMap ℤ_[p] E d₀ = algebraMap ℚ E s.twist) :
    M.reduction (s.rightDivisor A e) ⊆ s.goodForbidden (ρ (algebraMap ℤ_[p] _ d₀)) := by
  intro z hz
  rw [rightDivisor,sub_eq_add_neg] at hz
  rcases M.red_add _ _ hz with h|h
  · exact Set.mem_insert_of_mem _ (s.affineSource_reduction A ho true e he d₀ hd h)
  · have hz' := s.affineZero_reduction A (M.red_nsmul _ _ (M.red_neg _ h))
    exact Set.mem_insert_iff.mpr (Or.inl hz')

omit [Algebra (ZMod p) k] in
theorem rightFunction_reduction (ho : ¬ p ∣ s.supportProduct) (e : K)
    (he : e^2 = algebraMap ℚ K s.b) (d₀ : ℤ_[p])
    (hd : algebraMap ℤ_[p] E d₀ = algebraMap ℚ E s.twist) :
    M.reduction (M.div (Additive.ofMul (s.rightFunction A))) ⊆
      s.goodForbidden (ρ (algebraMap ℤ_[p] _ d₀)) := by
  rw [s.div_rightFunction A e he]
  exact (M.red_add _ _).trans (Set.union_subset
    (s.rightDivisor_reduction A ho e he d₀ hd) (s.rightDivisor_reduction A ho (-e) (by simpa using he) d₀ hd))

omit [Algebra (ZMod p) k] in
/-- This is the anti-invariance of the actual left divisor in the
Picard group. On the level of divisors it is the principal sum of the
two conjugate graphs. The conjugacy hypotheses are the action on the
coordinate graph construction and the rational infinity section. -/
theorem leftDivisor_anti (e : K) (he : e^2 = algebraMap ℚ K s.a)
    (τ : K ≃ₐ[ℚ] K) (hτ : τ e = -e)
    (hgraph : ∀ U H : K[X], M.conjugate (A.affineDiv (curveGraph _ U H)) =
      A.affineDiv (curveGraph _ (U.map τ.toRingHom) (H.map τ.toRingHom)))
    (hInf : M.conjugate M.infinity = M.infinity) :
    M.picConjugate (M.pic (s.leftDivisor A e)) = -(M.pic (s.leftDivisor A e)) := by
  have hmap (P : QPoly) : (qpol (K:=K) P).map τ.toRingHom = qpol P := map_qpol τ.toAlgHom P
  have hneg : (s.ordinate false e).map τ.toRingHom = s.ordinate false (-e) := by
    unfold ordinate
    rw [Polynomial.map_mul,Polynomial.map_C,map_mul,hmap]
    rw [show τ.toRingHom e = -e from hτ,
      show τ.toRingHom (algebraMap ℚ K (s.sourceScale false)) = _ from τ.commutes _]
  have hconj : M.conjugate (s.leftDivisor A e) = s.leftDivisor A (-e) := by
    rw [leftDivisor,leftDivisor,map_sub,map_nsmul,hInf]
    unfold affineSource sourceIdeal
    rw [hgraph,hmap,hneg]
  rw [← M.pic_conjugate,hconj]
  apply eq_neg_of_add_eq_zero_left
  have hP := s.source_monic_deg (K:=K) false
  have hminus : -(s.ordinate false e) = s.ordinate false (-e) := by simp [ordinate,neg_mul,map_neg]
  let d := algebraMap ℚ K s.twist
  let P := qpol (K:=K) (s.source false).U
  have hp0 : curveGraph d P (s.ordinate false e) * curveGraph d P (-(s.ordinate false e)) =
      Ideal.span {coordC d P} := by
    rw [hminus]
    exact s.source_graph_opposite false e he
  have hp := A.graph_opposite_div hP.1.ne_zero hp0
  simp only [hminus,hP.2] at hp
  have hp' : M.div (Additive.ofMul (A.polynomial (qpol (s.source false).U))) =
      s.leftDivisor A (-e) + s.leftDivisor A e := by
    rw [hp]
    unfold leftDivisor affineSource sourceIdeal
    simp only [show 2*2 = (4:ℕ) by decide,show (4:ℕ) = 2+2 by decide,add_nsmul]
    abel
  rw [← map_add,← hp']
  exact M.principal_class _

variable {Pts U G : Type*} [CommGroup U] [CommGroup G] {j : U →* G}

/-- Local moving witness and the two unit evaluations. This uses a
family of linear systems on the model, as furnished by Serre vanishing
for any class and finite nonempty forbidden locus off infinity. The
returned correction function has the exact prescribed divisor. -/
theorem outside_moved_from_class (ho : ¬ p ∣ s.supportProduct) (e w : K)
    (he : e^2 = algebraMap ℚ K s.a) (hw : w^2 = algebraMap ℚ K s.b)
    (d₀ : ℤ_[p]) (hd : algebraMap ℤ_[p] E d₀ = algebraMap ℚ E s.twist)
    (σ : k ≃+* k) (hσ : σ (ρ (algebraMap ℤ_[p] _ d₀)) = ρ (algebraMap ℤ_[p] _ d₀))
    (hred : ∀ z, M.redConjugate z = z.map (fun t => (σ t.1,σ t.2)))
    (systems : ∀ q (B : Set (Option (k × k))), B.Finite → B.Nonempty → M.redInfinity ∉ B →
      (∀ z, M.redConjugate z ∈ B ↔ z ∈ B) → Nonempty (M.LinearSystem q B))
    (V : M.ClosedPointEvaluation Pts j) (q : J)
    (hq : M.picConjugate q-q = M.pic (s.leftDivisor A e)) :
    let B := s.goodForbidden (ρ (algebraMap ℤ_[p] _ d₀))
    ∃ L : M.MovedDivisor (s.leftDivisor A e) q B,
      (∀ w' : K, w'^2 = algebraMap ℚ K s.b → V.eval L.function (s.rightDivisor A w') ∈ j.range) ∧
      V.eval (s.rightFunction A) L.divisor ∈ j.range ∧
      V.eval (s.rightFunction A) (M.conjugate L.divisor) ∈ j.range := by
  let δ := ρ (algebraMap ℤ_[p] _ d₀)
  let B := s.goodForbidden δ
  have hInf : M.redInfinity ∉ B := A.infinity_reduction ▸ s.goodForbidden_infinity δ
  have hσ' : σ.symm δ = δ := σ.injective (by simpa only [RingEquiv.apply_symm_apply] using hσ.symm)
  have hB (z : Option (k × k)) (hz : M.redConjugate z ∈ B) : z ∈ B := by
    rw [hred] at hz
    have hh := s.goodForbidden_map δ σ.symm hσ' _ hz
    cases z <;> simpa using hh
  have hstable (z : Option (k × k)) : M.redConjugate z ∈ B ↔ z ∈ B :=
    ⟨hB z,fun hz => by rw [hred]; exact s.goodForbidden_map δ σ hσ z hz⟩
  obtain ⟨S⟩ := systems q B (s.goodForbidden_finite ho δ) ⟨_,s.goodForbidden_zero δ⟩ hInf hstable
  obtain ⟨L⟩ := M.move_with_principal S hInf hB (s.leftDivisor_degree A e he) hq.symm
    (s.leftDivisor_avoids A ho e he d₀ hd)
  have hF := s.rightFunction_reduction A ho w hw d₀ hd
  refine ⟨L,fun w' hw' => ?_,?_,?_⟩
  · exact V.in_units _ _ (s.rightDivisor_degree A w' hw')
      (L.function_avoids.mono_right (s.rightDivisor_reduction A ho w' hw' d₀ hd))
  · exact V.in_units _ _ L.degree_zero (L.avoids.mono_right hF).symm
  · exact V.in_units _ _ (by rw [M.deg_conjugate,L.degree_zero]) (L.conjugate_avoids.mono_right hF).symm

variable {B : Type*} [AddCommGroup B]

/-- At a common nonsplit good place the moving witness can also be
constructed without choosing a local solubility witness for this seed.
The only Jacobian inputs are the residue Frobenius, Lang, Hensel and
invertibility of doubling in the formal kernel at an odd prime. -/
theorem outside_moved (ho : ¬ p ∣ s.supportProduct) (e w : K)
    (he : e^2 = algebraMap ℚ K s.a) (hw : w^2 = algebraMap ℚ K s.b)
    (d₀ : ℤ_[p]) (hd : algebraMap ℤ_[p] E d₀ = algebraMap ℚ E s.twist)
    (σ : k ≃+* k) (hσ : σ (ρ (algebraMap ℤ_[p] _ d₀)) = ρ (algebraMap ℤ_[p] _ d₀))
    (hred : ∀ z, M.redConjugate z = z.map (fun t => (σ t.1,σ t.2)))
    (systems : ∀ q (T : Set (Option (k × k))), T.Finite → T.Nonempty → M.redInfinity ∉ T →
      (∀ z, M.redConjugate z ∈ T ↔ z ∈ T) → Nonempty (M.LinearSystem q T))
    (V : M.ClosedPointEvaluation Pts j)
    (τ : K ≃ₐ[ℚ] K) (hτ : τ e = -e)
    (hgraph : ∀ U H : K[X], M.conjugate (A.affineDiv (curveGraph _ U H)) =
      A.affineDiv (curveGraph _ (U.map τ.toRingHom) (H.map τ.toRingHom)))
    (hInf : M.conjugate M.infinity = M.infinity)
    (red : J →+ B) (φ : B ≃+ B)
    (hpic : Function.Involutive M.picConjugate) (hredPic : ∀ q, red (M.picConjugate q) = φ (red q))
    (lang : Function.Surjective (fun b : B => φ b-b))
    (liftPoint : ∀ b, φ (φ b) = b → ∃ q, red q = b)
    (h2surj : ∀ x ∈ red.ker, ∃ y ∈ red.ker, (2:ℕ) • y = x)
    (h2inj : ∀ x ∈ red.ker, (2:ℕ) • x = 0 → x = 0) :
    let T := s.goodForbidden (ρ (algebraMap ℤ_[p] _ d₀))
    ∃ (q : J) (L : M.MovedDivisor (s.leftDivisor A e) q T),
      M.picConjugate q-q = M.pic (s.leftDivisor A e) ∧
      (∀ w' : K, w'^2 = algebraMap ℚ K s.b → V.eval L.function (s.rightDivisor A w') ∈ j.range) ∧
      V.eval (s.rightFunction A) L.divisor ∈ j.range ∧
      V.eval (s.rightFunction A) (M.conjugate L.divisor) ∈ j.range := by
  obtain ⟨q,hq⟩ := good_involutive_coboundary red M.picConjugate φ hpic hredPic lang liftPoint h2surj h2inj
    (M.pic (s.leftDivisor A e)) (s.leftDivisor_anti A e he τ hτ hgraph hInf)
  obtain ⟨L,hL⟩ := s.outside_moved_from_class A ho e w he hw d₀ hd σ hσ hred systems V q hq
  exact ⟨q,L,hq,hL⟩

end AtPrime
end PairSeed

namespace PairSeed.GoodQuadratic

variable {p : ℕ} [Fact p.Prime] {s : PairSeed} (T : s.GoodQuadratic p)
  {E : Type} [Field E] [Algebra ℚ E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] E]
  [IsScalarTower ℚ ℚ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
  {k D J F : Type*} [Field k] [Algebra (ZMod p) k] [AddCommGroup D] [AddCommGroup J] [CommGroup F]
  {M : GoodDivisorModel D J (Option (k × k)) F} {emb : T.Quad →ₐ[ℚ] E}
  {ρ : integralClosure ℤ_[p] E →+* k}
  {Pts U G B : Type*} [CommGroup U] [CommGroup G] [AddCommGroup B] {j : U →* G}

/-- The exterior local entry point for the actual unramified quadratic
field and selected signs. The twist lift, root equations, conjugation
of the roots and action on the reduced twist are computed here. -/
theorem moved_evaluations (A : s.SeedCharts (M:=M) (emb:=emb) (ρ:=ρ))
    (ho : ¬ p ∣ s.supportProduct) (σ : k ≃ₐ[ZMod p] k)
    (redBase : ∀ x : ℤ_[p], ρ (algebraMap ℤ_[p] _ x) = algebraMap (ZMod p) k (PadicInt.toZMod x))
    (hred : ∀ z, M.redConjugate z = z.map (fun t => (σ t.1,σ t.2)))
    (systems : ∀ q (S : Set (Option (k × k))), S.Finite → S.Nonempty → M.redInfinity ∉ S →
      (∀ z, M.redConjugate z ∈ S ↔ z ∈ S) → Nonempty (M.LinearSystem q S))
    (V : M.ClosedPointEvaluation Pts j)
    (hgraph : ∀ U H : T.Quad[X], M.conjugate (A.affineDiv (curveGraph _ U H)) =
      A.affineDiv (curveGraph _ (U.map T.conjugation.toRingHom) (H.map T.conjugation.toRingHom)))
    (hInf : M.conjugate M.infinity = M.infinity)
    (red : J →+ B) (φ : B ≃+ B)
    (hpic : Function.Involutive M.picConjugate) (hredPic : ∀ q, red (M.picConjugate q) = φ (red q))
    (lang : Function.Surjective (fun b : B => φ b-b))
    (liftPoint : ∀ b, φ (φ b) = b → ∃ q, red q = b)
    (h2surj : ∀ x ∈ red.ker, ∃ y ∈ red.ker, (2:ℕ) • y = x)
    (h2inj : ∀ x ∈ red.ker, (2:ℕ) • x = 0 → x = 0) :
    let S := s.goodForbidden (ρ (algebraMap ℤ_[p] _ (s.outsideTwist ho : ℤ_[p])))
    ∃ (q : J) (L : M.MovedDivisor (s.leftDivisor A T.leftRoot) q S),
      M.picConjugate q-q = M.pic (s.leftDivisor A T.leftRoot) ∧
      V.eval L.function (s.rightDivisor A T.rightRoot) ∈ j.range ∧
      V.eval L.function (s.rightDivisor A (-T.rightRoot)) ∈ j.range ∧
      V.eval (s.rightFunction A) L.divisor ∈ j.range ∧
      V.eval (s.rightFunction A) (M.conjugate L.divisor) ∈ j.range := by
  let d : ℤ_[p] := (s.outsideTwist ho : ℤ_[p])
  have hσ : σ (ρ (algebraMap ℤ_[p] _ d)) = ρ (algebraMap ℤ_[p] _ d) := by
    rw [redBase,σ.commutes]
  obtain ⟨q,L,hq,hR,hE,hτE⟩ := s.outside_moved A ho T.leftRoot T.rightRoot T.left_square T.right_square
    d (s.outsideTwist_map ho E) σ.toRingEquiv hσ hred systems V T.conjugation T.conjugation_left
    hgraph hInf red φ hpic hredPic lang liftPoint h2surj h2inj
  exact ⟨q,L,hq,hR _ T.right_square,hR _ (by simpa using T.right_square),hE,hτE⟩

end PairSeed.GoodQuadratic

#print axioms PairSeed.div_rightFunction
#print axioms PairSeed.rightFunction_value
#print axioms PairSeed.rightDivisor_base_class
#print axioms PairSeed.leftDivisor_avoids
#print axioms PairSeed.rightDivisor_reduction
#print axioms PairSeed.rightFunction_reduction
#print axioms PairSeed.outside_moved_from_class
#print axioms PairSeed.outside_moved
#print axioms PairSeed.GoodQuadratic.moved_evaluations
end
end Seven.Tower.Pairing
