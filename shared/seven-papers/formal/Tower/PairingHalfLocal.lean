import Tower.PairingRepresentatives
import Tower.PairingBranch
import Tower.PairingAssembly

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford NeighborPicard RationalSites
noncomputable section

private theorem map_qeval {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (φ : K →ₐ[ℚ] E) (m : K) (p : QPoly) : φ (QPoly.eval m p) = QPoly.eval (φ m) p := by
  induction p with
  | nil => simp
  | cons c p ih => simp only [QPoly.eval,map_add,map_mul,AlgHom.commutes,ih]

private theorem map_specialize {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (φ : K →ₐ[ℚ] E) (m : K) (p : BPoly) :
    (BPoly.specialize m p).map φ.toRingHom = BPoly.specialize (φ m) p := by
  induction p with
  | nil => simp
  | cons c p ih =>
    rw [BPoly.specialize_cons,BPoly.specialize_cons,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,ih]
    exact congrArg (fun x => C x + X * BPoly.specialize (φ m) p) (map_qeval φ m c)

namespace PairSeed
variable {K E : Type} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]

/-- Twice the branch class vanishes. Thus the two different base points
used in the cup evaluations give the same zero-degree source class. -/
theorem twice_zero_branch (s : PairSeed) :
    let d := algebraMap ℚ K s.twist
    let I := curveGraph d X 0
    ∃ hI : IsUnit (I : FracIdeal (Coordinate s.twist K)), (2:ℕ) • idealClass I hI = 0 := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let d := algebraMap ℚ K s.twist
  let I := curveGraph d X 0
  have hd : d ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr s.twist_ne
  have hX : coordC d X ≠ 0 := fun h => X_ne_zero (congrArg QuadraticAlgebra.re h)
  have h : I ^ 2 = Ideal.span {coordC d X} := branch_at_zero hd
  have hM : I * I = Ideal.span {coordC d X} := by simpa only [pow_two] using h
  have hI := (invertible_of_opposite hX hM).1
  have h1 : IsUnit ((1 : Ideal (Coordinate s.twist K)) : FracIdeal (Coordinate s.twist K)) := by
    rw [FractionalIdeal.coeIdeal_one]
    exact isUnit_one
  have hh := principal_product_class (show 1 * I^2 = Ideal.span {coordC d X} by rw [one_mul,h]) hX h1 hI
  have hz : idealClass 1 h1 = 0 := by
    change ClassGroup.mk (FractionRing (Coordinate s.twist K)) h1.unit = 1
    rw [show h1.unit = 1 by apply Units.ext; simp,map_one]
  rw [hz,zero_add] at hh
  exact ⟨hI,hh⟩

def halfIdeal (s : PairSeed) (m e : K) : Ideal (Coordinate s.twist K) :=
  curveGraph (algebraMap ℚ K s.twist) (halfAbscissa s.halfInput m) (halfOrdinate s.halfInput m e)

private theorem halfIdeals_opposite (s : PairSeed) (m e : K)
    (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ K s.a) :
    s.halfIdeal m e * s.halfIdeal m (-e) =
      Ideal.span {coordC (algebraMap ℚ K s.twist) (halfAbscissa s.halfInput m)} := by
  have h : halfOrdinate s.halfInput m (-e) = -halfOrdinate s.halfInput m e := by
    simp [halfOrdinate,map_neg,neg_mul]
  unfold halfIdeal
  rw [h]
  exact (s.half_graph m e hm he).2

private theorem halfAbscissa_monic (s : PairSeed) (m : K) : (halfAbscissa s.halfInput m).Monic := by
  unfold halfAbscissa BPoly.specialize
  rw [eval_wExpression,Mumford.eval_C,Mumford.eval_C]
  convert quadratic_monic (QPoly.eval m s.halfInput.wLinear) (QPoly.eval m s.halfInput.wConstant) using 1
  unfold quadratic
  ring

private theorem halfIdeal_unit (s : PairSeed) (m e : K)
    (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ K s.a) :
    IsUnit (s.halfIdeal m e : FracIdeal (Coordinate s.twist K)) :=
  (invertible_of_opposite (fun h => (s.halfAbscissa_monic m).ne_zero (congrArg QuadraticAlgebra.re h))
    (s.halfIdeals_opposite m e hm he)).1

def halfClass (s : PairSeed) (m e : K) (hm : QPoly.eval m s.halfInput.D = 0)
    (he : e^2 = algebraMap ℚ K s.a) : Pic s.twist K :=
  idealClass (s.halfIdeal m e) (s.halfIdeal_unit m e hm he)

theorem halfClass_neg (s : PairSeed) (m e : K) (hm : QPoly.eval m s.halfInput.D = 0)
    (he : e^2 = algebraMap ℚ K s.a) :
    s.halfClass m (-e) hm (by simpa using he) = -s.halfClass m e hm he := by
  apply eq_neg_of_add_eq_zero_right
  have h : coordC (algebraMap ℚ K s.twist) (halfAbscissa s.halfInput m) ≠ 0 :=
    fun h => (s.halfAbscissa_monic m).ne_zero (congrArg QuadraticAlgebra.re h)
  simpa only [halfClass,pow_one,one_nsmul] using principal_product_class
    (by simpa only [pow_one] using s.halfIdeals_opposite m e hm he) h
    (s.halfIdeal_unit m e hm he) (s.halfIdeal_unit m (-e) hm (by simpa using he)) (n:=1)

theorem source_add_half (s : PairSeed) (m e : K) (hm : QPoly.eval m s.halfInput.D = 0)
    (he : e^2 = algebraMap ℚ K s.a) :
    s.sourceClass false e he + (2:ℕ) • s.halfClass m e hm he = 0 := by
  have h : s.sourceIdeal false e * s.halfIdeal m e ^ 2 =
      Ideal.span {coordY _ - coordC _ (halfOrdinate s.halfInput m e)} := by
    simpa [sourceIdeal,halfIdeal,source,ordinate,sourceScale] using (s.half_graph m e hm he).1
  exact principal_product_class h (graph_principal_ne_zero _ _) (s.source_unit false e he)
    (s.halfIdeal_unit m e hm he)

theorem send_halfClass (s : PairSeed) (φ : K →ₐ[ℚ] E) (m e : K)
    (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ K s.a) :
    send s.twist φ (s.halfClass m e hm he) = s.halfClass (φ m) (φ e)
      (by rw [← map_qeval,hm,map_zero]) (by rw [← map_pow,he,AlgHom.commutes]) := by
  have h : (s.halfIdeal m e).map (baseChange s.twist φ) = s.halfIdeal (φ m) (φ e) := by
    simp only [halfIdeal,baseChange_graph,halfAbscissa,halfOrdinate,Polynomial.map_mul,
      Polynomial.map_C,map_specialize]
    rfl
  unfold send halfClass
  have hU := s.halfIdeal_unit (φ m) (φ e)
    (by rw [← map_qeval,hm,map_zero]) (by rw [← map_pow,he,AlgHom.commutes])
  rw [← h] at hU
  rw [map_idealClass _ _ _ _ hU]
  congr 1

/-- A completion-valued slope gives an actual local trivializer of the
signed first graph class. The ordinate is the same root as in localization. -/
theorem half_localizes (s : PairSeed) (v : Place) (m : completion v)
    (hm : QPoly.eval m s.halfInput.D = 0) :
    ∃ E : (geometric s.twist).L v, ∀ g,
      (geometric s.twist).embed v
        (signCochain (geometric s.twist) (s.sourcePoint false) (character s.a) (rational.res v g)) =
          (geometric s.twist).localAct v g E - E := by
  let i := IsScalarTower.toAlgHom ℚ (completion v) (Jacobian.Lᵥ v)
  let M := i m
  let e := Jacobian.incl v (root s.a)
  have hM : QPoly.eval M s.halfInput.D = 0 := by rw [← map_qeval,hm,map_zero]
  have he : e^2 = algebraMap ℚ (Jacobian.Lᵥ v) s.a := by
    rw [← map_pow,sq,AlgHom.commutes]
  let E : Pic s.twist (Jacobian.Lᵥ v) := s.halfClass M e hM he
  refine ⟨E,sign_local_half (geometric s.twist) (s.sourcePoint false) (character s.a) v E ?_ ?_⟩
  · rw [s.sourcePoint_local]
    exact s.source_add_half M e hM he
  · intro g
    let g' := (Jacobian.gal v g).restrictScalars ℚ
    change send s.twist g'.toAlgHom (s.halfClass M e hM he) = _
    rw [s.send_halfClass]
    have hM' : g' M = M := (Jacobian.gal v g).commutes m
    have hE' : g' e = if character s.a (rational.res v g) then -e else e := by
      change Jacobian.gal v g (Jacobian.incl v (root s.a)) = _
      rw [← Jacobian.commutes,quadratic_root_sign]
      split <;> simp [e]
    cases hbit : character s.a (rational.res v g)
    · simp only [hbit,Bool.false_eq_true,ite_false] at hE' ⊢
      change s.halfClass (g' M) (g' e) _ _ = s.halfClass M e hM he
      congr 1
    · simp only [hbit,ite_true] at hE' ⊢
      change s.halfClass (g' M) (g' e) _ _ = -s.halfClass M e hM he
      refine Eq.trans ?_ (s.halfClass_neg M e hM he)
      congr 1

#print axioms half_localizes
end PairSeed

namespace PairSeed

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
local instance : Fact (Nat.Prime 85121) := ⟨Seed.seed85121.1⟩
local instance : Fact (Nat.Prime 3617) := ⟨Seed.seed3617.1⟩

def IsHalfChart : PairSeed → Fin 3 → Prop
  | .minus79,i => i ≠ 0
  | .common85121,i => i ≠ 1
  | _,_ => True

private theorem slope19_of_padic {p : ℕ} [Fact p.Prime] (m : ℤ_[p])
    (h : aeval m Seed.octicPoly = 0) : QPoly.eval (m : ℚ_[p]) octic19 = 0 := by
  rw [octic19_eval,aeval_padic,h,PadicInt.coe_zero]

private theorem slope1027_of_padic {p : ℕ} [Fact p.Prime] (m : ℤ_[p])
    (h : aeval m Seed.f1027 = 0) : QPoly.eval (m : ℚ_[p]) octic1027 = 0 := by
  rw [octic1027_eval,aeval_padic,h,PadicInt.coe_zero]

set_option maxHeartbeats 700000 in
/-- At every half chart the same slope used in the numerical row
supplies a trivializing divisor. The exceptional charts are excluded. -/
theorem half_slope (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) (h : s.IsHalfChart i) :
    ∃ m : completion (s.chartPlace i), QPoly.eval m s.halfInput.D = 0 := by
  cases s <;> fin_cases i
  · exact (h rfl).elim
  · exact ⟨(A.slope13 : ℚ_[13]),slope1027_of_padic A.slope13 A.root13⟩
  · exact ⟨(A.slope19 : ℚ_[19]),slope1027_of_padic A.slope19 A.root19⟩
  · exact ⟨(A.slope3 : ℚ_[3]),slope19_of_padic A.slope3 A.root3⟩
  · exact (h rfl).elim
  · exact ⟨(A.slope85121 : ℚ_[85121]),slope19_of_padic A.slope85121 A.root85121⟩
  · exact ⟨(A.slope79 : ℚ_[79]),slope19_of_padic A.slope79 A.root79⟩
  · exact ⟨A.slopeReal,(real19_eval A.slopeReal).1.trans A.rootReal⟩
  · exact ⟨(A.slope85121 : ℚ_[85121]),slope19_of_padic A.slope85121 A.root85121⟩
  · exact ⟨(A.supplementSlope79 : ℚ_[79]),slope19_of_padic A.supplementSlope79 A.supplementRoot79⟩
  · exact ⟨A.supplementSlopeReal,(real19_eval A.supplementSlopeReal).1.trans A.supplementRootReal⟩
  · exact ⟨(A.slope3617 : ℚ_[3617]),slope19_of_padic A.slope3617 A.root3617⟩

theorem half_chart_trivial (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) (h : s.IsHalfChart i) :
    let v := s.chartPlace i
    ∃ E : (geometric s.twist).L v, ∀ g,
      (geometric s.twist).embed v
        (signCochain (geometric s.twist) (s.sourcePoint false) (character s.a) (rational.res v g)) =
          (geometric s.twist).localAct v g E - E := by
  obtain ⟨m,hm⟩ := s.half_slope A i h
  exact s.half_localizes (s.chartPlace i) m hm

#print axioms half_slope
#print axioms half_chart_trivial
end PairSeed
end
end Seven.Tower.Pairing
