import Tower.PairingChartConditions
import Tower.PairingExceptional
import Tower.PairingRepresentatives

namespace Seven.Tower.Pairing
open RationalSites Polynomial Seven.Mumford
open scoped QuadraticAlgebra
noncomputable section

section Quadratic
variable {K E : Type*} [Field K] [Field E] [Algebra K E] {d : K}

/-- The embedding selected by a specified square root in the target. -/
def quadraticRootMap (e : E) (he : e^2 = algebraMap K E d) :
    QuadraticAlgebra K d 0 →ₐ[K] E :=
  QuadraticAlgebra.lift ⟨e,by simpa [pow_two,Algebra.algebraMap_eq_smul_one] using he⟩

@[simp] theorem quadraticRootMap_omega (e : E) (he : e^2 = algebraMap K E d) :
    quadraticRootMap e he (ω : QuadraticAlgebra K d 0) = e := by
  simp [quadraticRootMap,QuadraticAlgebra.lift]

theorem quadraticRootMap_gal (e : E) (he : e^2 = algebraMap K E d)
    (g : E ≃ₐ[K] E) (χ : Bool) (h : g e = if χ then -e else e)
    (x : QuadraticAlgebra K d 0) :
    g (quadraticRootMap e he x) = quadraticRootMap e he (if χ then star x else x) := by
  cases χ
  · have eq : g.toAlgHom.comp (quadraticRootMap e he) = quadraticRootMap e he := by
      apply QuadraticAlgebra.algHom_ext
      simpa using h
    exact DFunLike.congr_fun eq x
  · have eq : g.toAlgHom.comp (quadraticRootMap e he) =
        (quadraticRootMap e he).comp QuadraticAlgebra.starAlgEquiv.toAlgHom := by
      apply QuadraticAlgebra.algHom_ext
      rw [AlgHom.comp_apply,AlgHom.comp_apply,quadraticRootMap_omega]
      have hw : star (ω : QuadraticAlgebra K d 0) = -ω := by ext <;> simp
      simpa [hw] using h
    exact DFunLike.congr_fun eq x

theorem quadratic_algHom_norm (j : QuadraticAlgebra K d 0 →ₐ[K] E) (x : QuadraticAlgebra K d 0) :
    algebraMap K E (QuadraticAlgebra.norm x) =
      j x * j (star x) := by
  rw [← map_mul,← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact (j.commutes _).symm

theorem quadratic_fixed_scalar (x : QuadraticAlgebra K d 0) (h : star x = x)
    [CharZero K] : x = algebraMap K _ x.re := by
  have hi : -x.im = x.im := (QuadraticAlgebra.im_star x).symm.trans (congrArg QuadraticAlgebra.im h)
  have h2 : 2*x.im = 0 := by linear_combination -hi
  have h0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  ext <;> simp [h0]

end Quadratic

namespace PairSeed
def localA (s : PairSeed) (v : Place) : LocalClosure v := Jacobian.incl v (root s.a)
def localB (s : PairSeed) (v : Place) : LocalClosure v := Jacobian.incl v (root s.b)

theorem localA_square (s : PairSeed) (v : Place) :
    (s.localA v)^2 = algebraMap (completion v) (LocalClosure v) (algebraMap ℚ (completion v) s.a) := by
  rw [localA,← map_pow,RationalSites.sq,AlgHom.commutes,IsScalarTower.algebraMap_apply ℚ (completion v)]

theorem localA_action (s : PairSeed) (v : Place) (g : LocalGalois v) :
    Jacobian.gal v g (s.localA v) = if (s.localBits v g).1 then -s.localA v else s.localA v := by
  rw [localA,← Jacobian.commutes,quadratic_root_sign]
  change Jacobian.incl v (if (s.localBits v g).1 then -root s.a else root s.a) = _
  split <;> simp

theorem localB_action (s : PairSeed) (v : Place) (g : LocalGalois v) :
    Jacobian.gal v g (s.localB v) = if (s.localBits v g).2 then -s.localB v else s.localB v := by
  rw [localB,← Jacobian.commutes,quadratic_root_sign]
  change Jacobian.incl v (if (s.localBits v g).2 then -root s.b else root s.b) = _
  split <;> simp

theorem localA_ne (s : PairSeed) (v : Place) : s.localA v ≠ 0 := by
  intro h
  have hn := (_root_.map_ne_zero (algebraMap ℚ (completion v))).mpr s.a_ne
  exact ((_root_.map_ne_zero (algebraMap (completion v) (LocalClosure v))).mpr hn)
    (by rw [← s.localA_square,h,zero_pow (by decide)])

theorem localB_ne (s : PairSeed) (v : Place) : s.localB v ≠ 0 := by
  intro h
  have hn := (_root_.map_ne_zero (algebraMap ℚ (completion v))).mpr s.b_ne
  exact ((_root_.map_ne_zero (algebraMap (completion v) (LocalClosure v))).mpr hn)
    (by rw [← s.localB_root,← localB,h,zero_pow (by decide)])

end PairSeed

local instance embeddingPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance embeddingPrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance embeddingFieldTwo : Fact (∀ r : ℚ_[2], r^2 ≠ 13 + 0*r) := quadraticTwo
local instance embeddingField71 : Fact (∀ r : ℚ_[71], r^2 ≠ 85121 + 0*r) := quadratic71

abbrev dyadicPlace : Place := finitePlace 2 (by decide)
abbrev exceptional71 : Place := finitePlace 71 (by decide)

local instance dyadicBaseAlgebra : Algebra (completion dyadicPlace) QuadTwo := by
  change Algebra ℚ_[2] QuadTwo
  infer_instance

local instance place71BaseAlgebra : Algebra (completion exceptional71) Quad71 := by
  change Algebra ℚ_[71] Quad71
  infer_instance

private theorem square_dyadic_omega :
    (13 * (PairSeed.minus79.localA dyadicPlace))^2 =
      algebraMap (completion dyadicPlace) (LocalClosure dyadicPlace) 13 := by
  rw [mul_pow,PairSeed.localA_square]
  have h : algebraMap ℚ (completion dyadicPlace) PairSeed.minus79.a = 1/13 := by
    change algebraMap ℚ ℚ_[2] (1/13) = (1/13 : ℚ_[2])
    norm_num
  rw [h,map_div₀,map_one,map_ofNat]
  norm_num

private theorem square_71_omega :
    (PairSeed.common85121.localA exceptional71)^2 =
      algebraMap (completion exceptional71) (LocalClosure exceptional71) 85121 := by
  rw [PairSeed.localA_square]
  congr 1

def dyadicRootMap : QuadTwo →ₐ[completion dyadicPlace] LocalClosure dyadicPlace :=
  quadraticRootMap _ square_dyadic_omega

def place71RootMap : Quad71 →ₐ[completion exceptional71] LocalClosure exceptional71 :=
  quadraticRootMap _ square_71_omega

theorem dyadicRootMap_gal (g : LocalGalois dyadicPlace) (x : QuadTwo) :
    Jacobian.gal dyadicPlace g (dyadicRootMap x) =
      dyadicRootMap (if (PairSeed.minus79.localBits dyadicPlace g).1 then star x else x) := by
  apply quadraticRootMap_gal
  rw [map_mul,map_ofNat,PairSeed.localA_action]
  split <;> simp [mul_neg]

theorem place71RootMap_gal (g : LocalGalois exceptional71) (x : Quad71) :
    Jacobian.gal exceptional71 g (place71RootMap x) =
      place71RootMap (if (PairSeed.common85121.localBits exceptional71 g).1 then star x else x) :=
  quadraticRootMap_gal _ square_71_omega _ _ (PairSeed.localA_action _ _ g) x

theorem dyadicRootMap_left :
    dyadicRootMap ((ω : QuadTwo)/13) = PairSeed.minus79.localA dyadicPlace := by
  rw [map_div₀,map_ofNat,show dyadicRootMap ω = 13 * PairSeed.minus79.localA dyadicPlace from
    quadraticRootMap_omega _ _]
  field_simp

theorem place71RootMap_left :
    place71RootMap (ω : Quad71) = PairSeed.common85121.localA exceptional71 :=
  quadraticRootMap_omega _ _

/-- The dyadic right ordinate uses the same quadratic field as the left
ordinate. Its sign in a fixed localization is recorded separately. -/
theorem dyadic_right_ratio (A : PairSeed.ChartArithmetic) :
    let r := algebraMap (completion dyadicPlace) (LocalClosure dyadicPlace) (A.ratio2 : ℚ_[2])
    let s := PairSeed.minus79
    s.localB dyadicPlace = r * s.localA dyadicPlace ∨
      s.localB dyadicPlace = -(r * s.localA dyadicPlace) := by
  let rK : completion dyadicPlace := (A.ratio2 : ℚ_[2])
  let i := algebraMap (completion dyadicPlace) (LocalClosure dyadicPlace)
  let r := i rK
  have h0 : (19 : ℚ_[2])*(A.ratio2 : ℚ_[2])^2 = 1027 := by
    simpa only [map_mul,map_pow,map_ofNat,PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]) A.dyadicRoot
  have h : (19 : completion dyadicPlace)*rK^2 = 1027 := h0
  have hr : (19 : LocalClosure dyadicPlace)*r^2 = 1027 := by
    calc
      19*r^2 = i (19*rK^2) := by rw [map_mul,map_pow,map_ofNat]
      _ = i 1027 := congrArg i h
      _ = 1027 := map_ofNat i _
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow,PairSeed.localA_square,PairSeed.localB,PairSeed.localB_root]
  have ha : algebraMap ℚ (completion dyadicPlace) PairSeed.minus79.a = 1/13 := by
    change algebraMap ℚ ℚ_[2] (1/13) = (1/13 : ℚ_[2])
    norm_num
  have hb : algebraMap ℚ (completion dyadicPlace) PairSeed.minus79.b = 79/19 := by
    change algebraMap ℚ ℚ_[2] (79/19) = (79/19 : ℚ_[2])
    norm_num
  rw [ha,hb,map_div₀,map_div₀,map_one,map_ofNat,map_ofNat,map_ofNat]
  linear_combination -hr / (19*13)

#print axioms dyadicRootMap_gal
#print axioms place71RootMap_gal
#print axioms dyadic_right_ratio
end
end Seven.Tower.Pairing
