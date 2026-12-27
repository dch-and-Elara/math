import Tower.PairingSeedData
import Tower.PairingBrauer
import Tower.RationalSites
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod

namespace Seven.Tower.Pairing
open Polynomial Seed RationalSites
open scoped BigOperators
noncomputable section

def finitePlace (p : ℕ) (hp : p.Prime) : Place := some ⟨p,hp⟩

theorem finitePlace_injective {p q : ℕ} {hp : p.Prime} {hq : q.Prime}
    (h : finitePlace p hp = finitePlace q hq) : p = q :=
  congrArg (fun v : Place => v.elim 0 Subtype.val) h

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
local instance : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
local instance : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩

structure LocalSymbol where
  place : Place
  radicand : completion place
  parameter : completion place

def LocalSymbol.invariant (L : LocalSymbol) : QmodZ := cyclicInvariant L.radicand L.parameter

private def padicSymbol {p : ℕ} [hp : Fact p.Prime] (d c : ℚ_[p]) : LocalSymbol :=
  ⟨finitePlace p hp.out,d,c⟩

private def realSymbol (d c : ℝ) : LocalSymbol := ⟨none,d,c⟩

namespace PairSeed

def chartPlace : PairSeed → Fin 3 → Place
  | .minus79 => ![finitePlace 2 (by decide),finitePlace 13 (by decide),finitePlace 19 (by decide)]
  | .common85121 => ![finitePlace 3 (by decide),finitePlace 71 (by decide),finitePlace 85121 seed85121.1]
  | .positive85121 => ![finitePlace 79 (by decide),none,finitePlace 85121 seed85121.1]
  | .positive3617 => ![finitePlace 79 (by decide),none,finitePlace 3617 seed3617.1]

theorem chartPlace_injective (s : PairSeed) : Function.Injective s.chartPlace := by
  intro i j h
  have e := congrArg (fun v : Place => v.elim 0 Subtype.val) h
  cases s <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem chartPlace_finite {s : PairSeed} {p : ℕ} (hp : p.Prime) :
    finitePlace p hp ∈ Set.range s.chartPlace ↔ p ∈ s.computedPrimes := by
  constructor
  · rintro ⟨i,hi⟩
    cases s <;> fin_cases i <;>
      first | (have h := finitePlace_injective hi; subst p; decide) | contradiction
  · intro h
    cases s <;> simp only [computedPrimes,List.mem_cons,List.not_mem_nil,or_false] at h <;>
      rcases h with h | h <;> first
        | (subst p; first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩)
        | (rcases h with h|h <;> subst p <;> first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩)

theorem outside_real {s : PairSeed} (h : (none : Place) ∉ Set.range s.chartPlace) :
    s = .minus79 ∨ s = .common85121 := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (h ⟨1,rfl⟩).elim
  · exact (h ⟨1,rfl⟩).elim

def minusSymbols (r : ℤ_[2]) (x : ℤ_[13]) (y : ℤ_[19]) : Fin 3 → LocalSymbol :=
  ![padicSymbol (79/19 : ℚ_[2]) ((↑(-262656*r-10621440 : ℤ_[2]) : ℚ_[2]) / (32/3)),
    padicSymbol (79/19 : ℚ_[13]) ((↑(aeval x n1027) : ℚ_[13]) / (d1027 : ℚ_[13])),
    padicSymbol (79/19 : ℚ_[19]) ((↑(aeval y n1027) : ℚ_[19]) / (d1027 : ℚ_[19]))]

def commonSymbols (t : ℤ_[3]) (z : ℤ_[85121]) : Fin 3 → LocalSymbol :=
  ![padicSymbol (85121 : ℚ_[3]) ((↑(aeval t numLPoly) : ℚ_[3]) / (denL : ℚ_[3])),
    padicSymbol (85121 : ℚ_[71]) (-9936764928/15625),
    padicSymbol (85121 : ℚ_[85121]) ((↑(aeval z numLPoly) : ℚ_[85121]) / (denL : ℚ_[85121]))]

def positiveSymbols {p : ℕ} [Fact p.Prime] (u : ℤ_[79]) (x : ℝ) (z : ℤ_[p]) : Fin 3 → LocalSymbol :=
  ![padicSymbol ((-247*(p : ℤ) : ℤ) : ℚ_[79]) ((↑(aeval u numCPoly) : ℚ_[79]) / (denC : ℚ_[79])),
    realSymbol (-247*(p : ℝ)) (realNum x / denC),
    padicSymbol ((-247*(p : ℤ) : ℤ) : ℚ_[p]) ((↑(aeval z numCPoly) : ℚ_[p]) / (denC : ℚ_[p]))]

structure Charts (s : PairSeed) where
  row : Fin 3 → LocalSymbol
  ordered : ∀ i, (row i).place = s.chartPlace i
  sum : ∑ i, (row i).invariant = halfInvariant

/-- Keep the completion-valued roots alongside the rows they define, so
the geometric certificate and the numerical invariant use the same lift. -/
structure ChartArithmetic where
  ratio2 : ℤ_[2]
  slope13 : ℤ_[13]
  slope19 : ℤ_[19]
  slope3 : ℤ_[3]
  slope79 : ℤ_[79]
  slopeReal : ℝ
  slope85121 : ℤ_[85121]
  supplementSlope79 : ℤ_[79]
  supplementSlopeReal : ℝ
  slope3617 : ℤ_[3617]
  dyadicRoot : 19*ratio2^2 = 1027
  root13 : aeval slope13 f1027 = 0
  root19 : aeval slope19 f1027 = 0
  root3 : aeval slope3 octicPoly = 0
  root79 : aeval slope79 octicPoly = 0
  rootReal : realF slopeReal = 0
  root85121 : aeval slope85121 octicPoly = 0
  residue85121 : PadicInt.toZMod slope85121 = 48048
  supplementRoot79 : aeval supplementSlope79 octicPoly = 0
  supplementRootReal : realF supplementSlopeReal = 0
  root3617 : aeval slope3617 octicPoly = 0
  residue3617 : PadicInt.toZMod slope3617 = 1100
  minusSum : ∑ i, (minusSymbols ratio2 slope13 slope19 i).invariant = halfInvariant
  commonSum : ∑ i, (commonSymbols slope3 slope85121 i).invariant = halfInvariant
  positiveSum : ∑ i, (positiveSymbols slope79 slopeReal slope85121 i).invariant = halfInvariant
  supplementSum :
    ∑ i, (positiveSymbols supplementSlope79 supplementSlopeReal slope3617 i).invariant = halfInvariant

def ChartArithmetic.charts (A : ChartArithmetic) (s : PairSeed) : s.Charts := by
  cases s
  · exact ⟨minusSymbols A.ratio2 A.slope13 A.slope19,by intro i; fin_cases i <;> rfl,A.minusSum⟩
  · exact ⟨commonSymbols A.slope3 A.slope85121,by intro i; fin_cases i <;> rfl,A.commonSum⟩
  · exact ⟨positiveSymbols A.slope79 A.slopeReal A.slope85121,by intro i; fin_cases i <;> rfl,A.positiveSum⟩
  · exact ⟨positiveSymbols A.supplementSlope79 A.supplementSlopeReal A.slope3617,
      by intro i; fin_cases i <;> rfl,A.supplementSum⟩

/-- The two certificates at 85121 are made from the same local root. -/
theorem chart_arithmetic : Nonempty ChartArithmetic := by
  obtain ⟨r,x,y,hr,hx,hy,hminus⟩ := minus_sum
  obtain ⟨t,u,w,z,ht,hu,hw,hz,hq,hcommon,hpositive⟩ := joint_sums
  obtain ⟨u',w',z',hu',hw',hz',hq',hsupplement⟩ := supplement_sum 1100 (Or.inl rfl)
  refine ⟨⟨r,x,y,t,u,w,z,u',w',z',hr,hx,hy,ht,hu,hw,hz,hq,hu',hw',hz',?_,?_,?_,?_,?_⟩⟩
  · simpa using hq'
  · rw [Fin.sum_univ_three]
    exact hminus
  · rw [Fin.sum_univ_three]
    exact hcommon
  · rw [Fin.sum_univ_three]
    simp only [LocalSymbol.invariant]
    simp [positiveSymbols,padicSymbol,realSymbol,Int.cast_mul,Int.cast_neg]
    norm_num at hpositive ⊢
    exact hpositive
  · rw [Fin.sum_univ_three]
    simp only [LocalSymbol.invariant]
    simp [positiveSymbols,padicSymbol,realSymbol,Int.cast_mul,Int.cast_neg]
    norm_num at hsupplement ⊢
    exact hsupplement

theorem chart_certificates : Nonempty (Charts .minus79 × Charts .common85121 ×
    Charts .positive85121 × Charts .positive3617) :=
  chart_arithmetic.map fun C => ⟨C.charts .minus79,C.charts .common85121,
    C.charts .positive85121,C.charts .positive3617⟩

def checkedChartArithmetic : ChartArithmetic := Classical.choice chart_arithmetic

end PairSeed

/-- Local class field theory on the quadratic relative Brauer groups.
The maps are specified over the actual completions, including the real place. -/
structure RelativeBrauer where
  Br : Place → Type
  [group : ∀ v, AddCommGroup (Br v)]
  invariant : ∀ v, Br v →+ QmodZ
  cyclic : ∀ (v : Place) (d : completion v), d ≠ 0 →
    Additive ((completion v)ˣ ⧸ normSubgroup d) →+ Br v
  injectiveInvariant : ∀ v d hd, Function.Injective ((invariant v).comp (cyclic v d hd))

attribute [instance] RelativeBrauer.group

namespace RelativeBrauer
variable (B : RelativeBrauer)

def symbol (L : LocalSymbol) (hd : L.radicand ≠ 0) (hc : L.parameter ≠ 0) : B.Br L.place :=
  B.cyclic L.place L.radicand hd (Additive.ofMul (normClass L.radicand (Units.mk0 L.parameter hc)))

theorem symbol_invariant (L : LocalSymbol) (hd : L.radicand ≠ 0) (hc : L.parameter ≠ 0) :
    B.invariant L.place (B.symbol L hd hc) = L.invariant :=
  cyclicInvariant_eq_of_injective _ _ _ (B.injectiveInvariant _ _ _)

/-- An integral normalized two-cocycle at an odd place gives the zero
Brauer class. A local representative is provided as an equality of
classes, before taking any invariant. -/
theorem unit_class_zero {p : ℕ} [hp : Fact p.Prime] (h₂ : p ≠ 2)
    (d : ℤ_[p]) (hd : IsUnit d) (u : ℤ_[p]ˣ)
    (hn : (d : ℚ_[p]) ≠ 0) :
    B.symbol (padicSymbol (d : ℚ_[p]) (u : ℚ_[p])) hn
      (PadicInt.coe_ne_zero.mpr u.ne_zero) = 0 := by
  let c : ℚ_[p]ˣ := Units.mk0 ((u : ℤ_[p]) : ℚ_[p]) (PadicInt.coe_ne_zero.mpr u.ne_zero)
  have h := (normClass_one_iff (d : ℚ_[p]) c).mpr (good_unit_norm h₂ d u hd u.isUnit)
  change B.cyclic (finitePlace p hp.out) (d : ℚ_[p]) hn
    (Additive.ofMul (normClass (d : ℚ_[p]) c)) = 0
  rw [h]
  exact (B.cyclic (finitePlace p hp.out) (d : ℚ_[p]) hn).map_zero

theorem unramified_class_zero {p : ℕ} [hp : Fact p.Prime] (h₂ : p ≠ 2)
    (d : ℤ_[p]) (hd : IsUnit d) (hn : (d : ℚ_[p]) ≠ 0)
    (valueClass : B.Br (finitePlace p hp.out))
    (value : Bool → Bool → (QuadraticAlgebra ℤ_[p] d 0)ˣ)
    (normalized : ∀ a, value false a = 1 ∧ value a false = 1)
    (cocycle : ∀ a b c : Bool,
      (if a then star (value b c : QuadraticAlgebra ℤ_[p] d 0)
       else (value b c : QuadraticAlgebra ℤ_[p] d 0)) * value a (b ^^ c) =
        value (a ^^ b) c * (value a b : QuadraticAlgebra ℤ_[p] d 0))
    (compare : ∀ u : ℤ_[p]ˣ, (value true true : QuadraticAlgebra ℤ_[p] d 0) =
      algebraMap ℤ_[p] _ (u : ℤ_[p]) →
      valueClass = B.symbol (padicSymbol (d : ℚ_[p]) (u : ℚ_[p])) hn
        (PadicInt.coe_ne_zero.mpr u.ne_zero)) : valueClass = 0 := by
  obtain ⟨u,hu,_⟩ := good_cyclic_cocycle h₂ d hd value normalized cocycle
  exact (compare u hu).trans (B.unit_class_zero h₂ d hd u hn)

end RelativeBrauer

open scoped Classical in
/-- Finite support reduction in the Albanese–Picard formula. This uses
the same class for every place and the three checked cyclic representatives. -/
theorem global_sum {s : PairSeed} (C : s.Charts) (B : RelativeBrauer)
    (localClass : ∀ v, B.Br v)
    (matchSymbol : ∀ i, ∃ (hd : (C.row i).radicand ≠ 0) (hc : (C.row i).parameter ≠ 0),
      localClass (C.row i).place = B.symbol (C.row i) hd hc)
    (outside : ∀ v ∉ Set.range s.chartPlace, localClass v = 0) :
    ∑ᶠ v, B.invariant v (localClass v) = halfInvariant := by
  let place := fun i => (C.row i).place
  have hinj : Function.Injective place := fun i j h => s.chartPlace_injective
    ((C.ordered i).symm.trans (h.trans (C.ordered j)))
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image place)]
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h),← C.sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hd,hc,hm⟩ := matchSymbol i
    exact (congrArg (B.invariant _) hm).trans (B.symbol_invariant _ hd hc)
  · intro v hv
    by_contra h
    have h' : v ∉ Set.range s.chartPlace := by
      rintro ⟨i,rfl⟩
      exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,C.ordered i⟩)
    exact hv (by simp [outside v h'])

/-- The source formula supplies the sum of invariants of the local
Albanese–Picard cocycle classes. No value of the entry is supplied. -/
def cross_from_local_classes {A : Type} [AddCommGroup A] {s : PairSeed}
    (C : s.Charts) (B : RelativeBrauer) (localClass : ∀ v, B.Br v)
    (pair : A →+ A →+ QmodZ) (alt : ∀ x, pair x x = 0) (x y : A)
    (hx : (2:ℕ) • x = 0) (hy : (2:ℕ) • y = 0)
    (formula : pair x y = ∑ᶠ v, B.invariant v (localClass v))
    (matchSymbol : ∀ i, ∃ (hd : (C.row i).radicand ≠ 0) (hc : (C.row i).parameter ≠ 0),
      localClass (C.row i).place = B.symbol (C.row i) hd hc)
    (outside : ∀ v ∉ Set.range s.chartPlace, localClass v = 0) : Plane.Cross A QmodZ where
  pair := pair
  alt := alt
  x := x
  y := y
  x2 := hx
  y2 := hy
  entry := (formula.trans (global_sum C B localClass matchSymbol outside)).trans_ne half_ne_zero

#print axioms PairSeed.chart_certificates
#print axioms RelativeBrauer.unit_class_zero
#print axioms RelativeBrauer.unramified_class_zero
#print axioms cross_from_local_classes
end
end Seven.Tower.Pairing
