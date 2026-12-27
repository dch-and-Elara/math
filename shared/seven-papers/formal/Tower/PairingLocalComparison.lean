import Tower.PairingAssembly
import Tower.PairingCharacters
import Tower.PairingCups

namespace Seven.Tower.Pairing
open RationalSites Primes.Data
noncomputable section
open scoped Classical

abbrev LocalGalois (v : Place) := rational.Gv v
abbrev LocalClosure (v : Place) := Jacobian.Lᵥ v
abbrev LocalTwoCochain (v : Place) := LocalGalois v → LocalGalois v → LocalClosure v

def localBit (v : Place) (e : LocalClosure v) (g : LocalGalois v) : Bool :=
  decide (Jacobian.gal v g e ≠ e)

def cyclicCochain (v : Place) (e : LocalClosure v) (c : completion v) : LocalTwoCochain v :=
  fun g h => (algebraMap (completion v) (LocalClosure v) c) ^ (bit (localBit v e g)*bit (localBit v e h))

def localBoundary (v : Place) (a : LocalGalois v → LocalClosure v) : LocalTwoCochain v :=
  fun g h => Jacobian.gal v g (a h) * a g / a (g*h)

/-- Class field theory and the cyclic crossed-product construction. The
relation `represents` is on cocycles of the actual local absolute Galois
group, with values in the units of its separable closure. The rules use
continuous coboundaries and quadratic inflation and make no pairing claim. -/
structure LocalBrauerComparison (B : RelativeBrauer) where
  represents : ∀ v, LocalTwoCochain v → B.Br v → Prop
  unique : ∀ v (c : LocalTwoCochain v) u w, represents v c u → represents v c w → u = w
  trivial : ∀ v, represents v (fun _ _ => 1) 0
  changeByBoundary : ∀ v (c : LocalTwoCochain v) (u : B.Br v)
    (a : LocalGalois v → LocalClosure v), IsLocallyConstant a → (∀ g, a g ≠ 0) →
    represents v c u → represents v (fun g h => c g h * localBoundary v a g h) u
  cyclic : ∀ (L : LocalSymbol) (hd : L.radicand ≠ 0) (hc : L.parameter ≠ 0)
    (e : LocalClosure L.place),
    e^2 = algebraMap (completion L.place) (LocalClosure L.place) L.radicand →
    represents L.place (cyclicCochain L.place e L.parameter) (B.symbol L hd hc)

namespace LocalBrauerComparison
variable {B : RelativeBrauer} (F : LocalBrauerComparison B)

theorem from_trivial (v : Place) (γ : LocalTwoCochain v) (u : B.Br v)
    (hγ : F.represents v γ u) (h : ∀ g k, γ g k = 1) : u = 0 := by
  have e : γ = fun _ _ => 1 := funext fun g => funext (h g)
  rw [e] at hγ
  exact F.unique _ _ _ _ hγ (F.trivial v)

/-- A locally trivialized half gives the cyclic class after the explicit
trace coboundary. The field parameter is the one fixed by the base field. -/
theorem from_half_cups (L : LocalSymbol) (hd : L.radicand ≠ 0) (hc : L.parameter ≠ 0)
    (e : LocalClosure L.place)
    (he : e^2 = algebraMap (completion L.place) (LocalClosure L.place) L.radicand)
    (χ : LocalGalois L.place → Bits) (hχ : IsLocallyConstant χ)
    (hmul : ∀ g h, χ (g*h) = xor (χ g) (χ h))
    (hχ₂ : ∀ g, (χ g).2 = localBit L.place e g)
    (k kbar R z zbar : LocalClosure L.place) (hk : k ≠ 0) (hR : R ≠ 0) (hz : z ≠ 0) (hzb : zbar ≠ 0)
    (hprod : k*kbar = z*zbar)
    (hC : algebraMap (completion L.place) (LocalClosure L.place) L.parameter = (1+k/z)*(1+kbar/zbar)/R)
    (ha : ∀ g, Jacobian.gal L.place g (k/z) = if swaps (χ g) then kbar/zbar else k/z)
    (u : B.Br L.place) (hu : F.represents L.place (fun g h => halfCups k kbar R z zbar (χ g) (χ h)) u) :
    u = B.symbol L hd hc := by
  let c := algebraMap (completion L.place) (LocalClosure L.place) L.parameter
  have hcn : c ≠ 0 := fun h => hc ((algebraMap (completion L.place) (LocalClosure L.place)).injective
    (h.trans (map_zero _).symm))
  have hs : 1+k/z ≠ 0 := fun h => hcn (by simp [c,hC,h])
  let a : LocalGalois L.place → LocalClosure L.place := fun g => (1+k/z) ^ bit (χ g).2
  have h₁ : IsLocallyConstant a := hχ.comp (fun x => (1+k/z) ^ bit x.2)
  have h₂ : ∀ g, a g ≠ 0 := fun g => zpow_ne_zero _ hs
  have hre := F.changeByBoundary _ _ _ a h₁ h₂ hu
  have eFormula : (fun g h => halfCups k kbar R z zbar (χ g) (χ h) * localBoundary L.place a g h) =
      cyclicCochain L.place e L.parameter := by
    funext g h
    unfold localBoundary a cyclicCochain
    rw [hmul,← hχ₂,← hχ₂]
    exact half_cups_cyclic_at (Jacobian.gal L.place g).toRingEquiv hk hR hz hzb hprod
      hC hcn (χ g) (χ h) (ha g)
  rw [eFormula] at hre
  exact F.unique _ _ _ _ hre (F.cyclic L hd hc e he)

/-- At an unramified quadratic place the integral cocycle itself reduces
to a cyclic scalar. No local value or zero-class hypothesis is used. -/
theorem from_integral_cocycle {p : ℕ} [hp : Fact p.Prime] (h₂ : p ≠ 2)
    (d : ℤ_[p]) (hd : IsUnit d) (hn : (d : ℚ_[p]) ≠ 0)
    (e : LocalClosure (finitePlace p hp.out))
    (he : e^2 = algebraMap (completion (finitePlace p hp.out)) (LocalClosure (finitePlace p hp.out)) (d : ℚ_[p]))
    (j : QuadraticAlgebra ℤ_[p] d 0 →+* LocalClosure (finitePlace p hp.out))
    (hj : ∀ x : ℤ_[p], j (algebraMap ℤ_[p] _ x) =
      algebraMap (completion (finitePlace p hp.out)) (LocalClosure (finitePlace p hp.out)) (x : ℚ_[p]))
    (value : Bool → Bool → (QuadraticAlgebra ℤ_[p] d 0)ˣ)
    (normalized : ∀ b, value false b = 1 ∧ value b false = 1)
    (cocycle : ∀ a b c : Bool,
      (if a then star (value b c : QuadraticAlgebra ℤ_[p] d 0)
       else (value b c : QuadraticAlgebra ℤ_[p] d 0)) * value a (b ^^ c) =
        value (a ^^ b) c * (value a b : QuadraticAlgebra ℤ_[p] d 0))
    (u : B.Br (finitePlace p hp.out))
    (hu : F.represents (finitePlace p hp.out)
      (fun g h => j (value (localBit _ e g) (localBit _ e h))) u) : u = 0 := by
  obtain ⟨c,hc,_⟩ := good_cyclic_cocycle h₂ d hd value normalized cocycle
  let L : LocalSymbol := ⟨finitePlace p hp.out,(d : ℚ_[p]),((c : ℤ_[p]) : ℚ_[p])⟩
  have hcn : L.parameter ≠ 0 := PadicInt.coe_ne_zero.mpr c.ne_zero
  have h : (fun (g h : LocalGalois (finitePlace p hp.out)) =>
      j (value (localBit _ e g) (localBit _ e h))) = cyclicCochain L.place e L.parameter := by
    funext g k
    have hform (a b : Bool) : j (value a b) =
        (algebraMap (completion (finitePlace p hp.out)) (LocalClosure (finitePlace p hp.out))
          ((c : ℤ_[p]) : ℚ_[p])) ^ (bit a * bit b) := by
      cases a <;> cases b <;>
        simp [bit,(normalized false).1,(normalized true).1,(normalized true).2,hc,hj]
    exact hform (localBit _ e g) (localBit _ e k)
  rw [h] at hu
  exact (F.unique _ _ _ _ hu (F.cyclic L hn hcn e he)).trans (B.unit_class_zero h₂ d hd c hn)

end LocalBrauerComparison

namespace PairSeed

def localBits (s : PairSeed) (v : Place) (g : LocalGalois v) : Bits :=
  s.bits (rational.res v g)

def SplitAt (s : PairSeed) (v : Place) : Prop :=
  (∀ g, (s.localBits v g).1 = false) ∨ (∀ g, (s.localBits v g).2 = false)

theorem localBits_mul (s : PairSeed) (v : Place) (g h : LocalGalois v) :
    s.localBits v (g*h) = xor (s.localBits v g) (s.localBits v h) := by
  exact (congrArg s.bits ((localMap v).map_mul g h)).trans
    (s.bits_mul (localMap v g) (localMap v h))

theorem localBits_lc (s : PairSeed) (v : Place) : IsLocallyConstant (s.localBits v) :=
  s.bits_lc.comp_continuous (localMap v).continuous

theorem localB_root (s : PairSeed) (v : Place) :
    (Jacobian.incl v (root s.b))^2 =
      algebraMap (completion v) (LocalClosure v) (algebraMap ℚ (completion v) s.b) := by
  rw [← map_pow,sq,AlgHom.commutes,IsScalarTower.algebraMap_apply ℚ (completion v) (LocalClosure v)]

theorem localB_bit (s : PairSeed) (v : Place) (g : LocalGalois v) :
    (s.localBits v g).2 = localBit v (Jacobian.incl v (root s.b)) g := by
  unfold localBits bits character localBit
  rw [← Jacobian.commutes]
  let x : L := (rational.res v g : Absolute) (root s.b)
  change decide (x ≠ root s.b) =
    decide (Jacobian.incl v x ≠ Jacobian.incl v (root s.b))
  have h : Jacobian.incl v x = Jacobian.incl v (root s.b) ↔ x = root s.b :=
    ⟨fun h => (Jacobian.incl v).injective h,fun h => congrArg (Jacobian.incl v) h⟩
  simp only [ne_eq,h]

end PairSeed

/-- The raw normalized cups at a split place. With the left character
split the trivializing divisor is the zero divisor, so its evaluation is 1. -/
structure SplitCups {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (s : PairSeed) (v : Place) (u : B.Br v) where
  z : LocalClosure v
  zbar : LocalClosure v
  first : LocalTwoCochain v
  second : LocalGalois v → LocalClosure v
  zeroDivisor : (∀ g, (s.localBits v g).1 = false) → ∀ g, second g = 1
  raw : F.represents v (fun g h =>
    (first g h ^ (bit (s.localBits v g).1 * bit (s.localBits v h).2)) /
      (second g ^ bit (s.localBits v h).2 *
        cochain z zbar (s.localBits v g) (s.localBits v h))) u

theorem SplitCups.zero {B : RelativeBrauer} {F : LocalBrauerComparison B}
    {s : PairSeed} {v : Place} {u : B.Br v} (C : SplitCups F s v u) (h : s.SplitAt v) :
    u = 0 := by
  apply F.from_trivial _ _ _ C.raw
  intro g k
  rcases h with h|h
  · simp [h g,bit,C.zeroDivisor h,cochain_split_left _ _ _ _ (h g)]
  · simp [h k,bit,cochain_split_right _ _ _ _ (h k)]

/-- A normalized integral unit representative over the quadratic étale
algebra of the good local model. The geometric comparison must supply
the unit cochain and its embedding into the local closure. -/
structure IntegralCups {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (p : ℕ) [hp : Fact p.Prime] (u : B.Br (finitePlace p hp.out)) where
  d : ℤ_[p]
  unit : IsUnit d
  e : LocalClosure (finitePlace p hp.out)
  square : e^2 = algebraMap (completion (finitePlace p hp.out)) _ (d : ℚ_[p])
  emb : QuadraticAlgebra ℤ_[p] d 0 →+* LocalClosure (finitePlace p hp.out)
  onScalar : ∀ x : ℤ_[p], emb (algebraMap ℤ_[p] _ x) =
    algebraMap (completion (finitePlace p hp.out)) _ (x : ℚ_[p])
  value : Bool → Bool → (QuadraticAlgebra ℤ_[p] d 0)ˣ
  normalized : ∀ b, value false b = 1 ∧ value b false = 1
  cocycle : ∀ a b c : Bool,
    (if a then star (value b c : QuadraticAlgebra ℤ_[p] d 0)
      else (value b c : QuadraticAlgebra ℤ_[p] d 0)) * value a (b ^^ c) =
      value (a ^^ b) c * (value a b : QuadraticAlgebra ℤ_[p] d 0)
  raw : F.represents (finitePlace p hp.out)
    (fun g h => emb (value (localBit _ e g) (localBit _ e h))) u

theorem IntegralCups.zero {B : RelativeBrauer} {F : LocalBrauerComparison B}
    {p : ℕ} [hp : Fact p.Prime] {u : B.Br (finitePlace p hp.out)}
    (C : IntegralCups F p u) (h₂ : p ≠ 2) : u = 0 :=
  F.from_integral_cocycle h₂ C.d C.unit (PadicInt.coe_ne_zero.mpr C.unit.ne_zero)
    C.e C.square C.emb C.onScalar C.value C.normalized C.cocycle u C.raw

/-- At a computed place the actual AP class must be represented by a
cyclic cochain. This is a comparison of cocycles before taking invariants. -/
structure CyclicCups {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (L : LocalSymbol) (u : B.Br L.place) where
  radicand_ne : L.radicand ≠ 0
  parameter_ne : L.parameter ≠ 0
  e : LocalClosure L.place
  square : e^2 = algebraMap (completion L.place) (LocalClosure L.place) L.radicand
  raw : F.represents L.place (cyclicCochain L.place e L.parameter) u

theorem CyclicCups.eq_symbol {B : RelativeBrauer} {F : LocalBrauerComparison B}
    {L : LocalSymbol} {u : B.Br L.place} (C : CyclicCups F L u) :
    u = B.symbol L C.radicand_ne C.parameter_ne :=
  F.unique _ _ _ _ C.raw (F.cyclic L C.radicand_ne C.parameter_ne C.e C.square)

namespace CyclicCups
variable {B : RelativeBrauer} (F : LocalBrauerComparison B)

def of_half (L : LocalSymbol) (hd : L.radicand ≠ 0) (hc : L.parameter ≠ 0)
    (e : LocalClosure L.place)
    (he : e^2 = algebraMap (completion L.place) (LocalClosure L.place) L.radicand)
    (χ : LocalGalois L.place → Bits) (hχ : IsLocallyConstant χ)
    (hmul : ∀ g h, χ (g*h) = xor (χ g) (χ h))
    (hχ₂ : ∀ g, (χ g).2 = localBit L.place e g)
    (k kbar R z zbar : LocalClosure L.place) (hk : k ≠ 0) (hR : R ≠ 0) (hz : z ≠ 0) (hzb : zbar ≠ 0)
    (hprod : k*kbar = z*zbar)
    (hC : algebraMap (completion L.place) (LocalClosure L.place) L.parameter = (1+k/z)*(1+kbar/zbar)/R)
    (ha : ∀ g, Jacobian.gal L.place g (k/z) = if swaps (χ g) then kbar/zbar else k/z)
    (u : B.Br L.place) (hu : F.represents L.place (fun g h => halfCups k kbar R z zbar (χ g) (χ h)) u) :
    CyclicCups F L u := by
  refine ⟨hd,hc,e,he,?_⟩
  rw [F.from_half_cups L hd hc e he χ hχ hmul hχ₂ k kbar R z zbar hk hR hz hzb hprod hC ha u hu]
  exact F.cyclic L hd hc e he

/-- Norm factors in the raw common-character or conjugate-factor formula
do not change the local Brauer class. -/
def of_conjugate (v : Place) (d : completion v) (hd : d ≠ 0)
    (e : LocalClosure v) (he : e^2 = algebraMap (completion v) (LocalClosure v) d)
    (N z h : (completion v)ˣ) (R : (QuadraticAlgebra (completion v) d 0)ˣ)
    (u : B.Br v) (raw : F.represents v
      (cyclicCochain v e (((N/(h^2 * Units.map QuadraticAlgebra.norm R))/z : (completion v)ˣ) : completion v)) u) :
    CyclicCups F ⟨v,d,((N/z : (completion v)ˣ) : completion v)⟩ u := by
  let c := (N/(h^2 * Units.map QuadraticAlgebra.norm R))/z
  let L : LocalSymbol := ⟨v,d,c⟩
  let T : LocalSymbol := ⟨v,d,↑(N/z)⟩
  have eq := F.unique v _ u (B.symbol L hd c.ne_zero) raw (F.cyclic L hd c.ne_zero e he)
  have hsym : B.symbol L hd c.ne_zero = B.symbol T hd (N/z).ne_zero := by
    change B.cyclic v d hd (Additive.ofMul (normClass d (Units.mk0 ↑c _))) =
      B.cyclic v d hd (Additive.ofMul (normClass d (Units.mk0 ↑(N/z) _)))
    rw [show Units.mk0 ↑c c.ne_zero = c by exact Units.ext rfl,
      show Units.mk0 ↑(N/z) (N/z).ne_zero = N/z by exact Units.ext rfl]
    rw [conjugate_cups_cyclic d N z h R]
  refine ⟨hd,(N/z).ne_zero,e,he,?_⟩
  have hC := F.cyclic T hd (N/z).ne_zero e he
  rw [← hsym,← eq] at hC
  exact hC

end CyclicCups

/-- Eliminate every place outside the three explicit charts. The only
input at a good nonsplit place is a representative by integral units. -/
theorem outside_from_cups {s : PairSeed} {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (u : ∀ v, B.Br v)
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups F s v (u v)))
    (good : ∀ (p : ℕ) [hp : Fact p.Prime], ¬p ∣ s.supportProduct →
      s.SplitAt (finitePlace p hp.out) ∨ Nonempty (IntegralCups F p (u (finitePlace p hp.out))))
    (v : Place) (hv : v ∉ Set.range s.chartPlace) : u v = 0 := by
  cases v with
  | none =>
    have h : s.SplitAt none := Or.inl (s.real_split_bits (PairSeed.outside_real hv))
    exact (split none h).elim (fun C => C.zero h)
  | some P =>
    let p := P.val
    let hp : Fact p.Prime := ⟨P.property⟩
    change u (finitePlace p hp.out) = 0
    rcases s.prime_cases hp.out with hs|hc|ho
    · have h : s.SplitAt (finitePlace p hp.out) := s.finite_split_uniform hs
      exact (split _ h).elim (fun C => C.zero h)
    · exact (hv ((PairSeed.chartPlace_finite hp.out).mpr hc)).elim
    · rcases good p ho with hs|C
      · exact (split _ hs).elim (fun C => C.zero hs)
      · exact C.elim (fun e => e.zero (s.outside_odd ho))

/-- Entry point for two marked Sha classes. The AP formula supplies the
same local Brauer classes at every place, and the witnesses concern their
representatives. The entry is computed by the checked sum for the seed. -/
def cross_from_cups {A : Type} [AddCommGroup A] {s : PairSeed} {B : RelativeBrauer}
    (F : LocalBrauerComparison B) (C : s.Charts) (u : ∀ v, B.Br v)
    (pair : A →+ A →+ QmodZ) (alt : ∀ x, pair x x = 0) (x y : A)
    (hx : (2:ℕ) • x = 0) (hy : (2:ℕ) • y = 0)
    (formula : pair x y = ∑ᶠ v, B.invariant v (u v))
    (computed : ∀ i, Nonempty (CyclicCups F (C.row i) (u (C.row i).place)))
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups F s v (u v)))
    (good : ∀ (p : ℕ) [hp : Fact p.Prime], ¬p ∣ s.supportProduct →
      s.SplitAt (finitePlace p hp.out) ∨ Nonempty (IntegralCups F p (u (finitePlace p hp.out)))) :
    Plane.Cross A QmodZ :=
  cross_from_local_classes C B u pair alt x y hx hy formula
    (fun i => (computed i).elim (fun e => ⟨e.radicand_ne,e.parameter_ne,e.eq_symbol⟩))
    (outside_from_cups F u split good)

/-- Use the checked local roots and symbol rows for a seed directly.
Callers supply the AP representatives of their marked pair. -/
def cross_for_seed {A : Type} [AddCommGroup A] (s : PairSeed) {B : RelativeBrauer}
    (F : LocalBrauerComparison B) (u : ∀ v, B.Br v)
    (pair : A →+ A →+ QmodZ) (alt : ∀ x, pair x x = 0) (x y : A)
    (hx : (2:ℕ) • x = 0) (hy : (2:ℕ) • y = 0)
    (formula : pair x y = ∑ᶠ v, B.invariant v (u v))
    (computed : ∀ i, let row := (PairSeed.checkedChartArithmetic.charts s).row i
      Nonempty (CyclicCups F row (u row.place)))
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups F s v (u v)))
    (good : ∀ (p : ℕ) [hp : Fact p.Prime], ¬p ∣ s.supportProduct →
      s.SplitAt (finitePlace p hp.out) ∨ Nonempty (IntegralCups F p (u (finitePlace p hp.out)))) :
    Plane.Cross A QmodZ :=
  cross_from_cups F (PairSeed.checkedChartArithmetic.charts s) u pair alt x y hx hy
    formula computed split good

#print axioms LocalBrauerComparison.from_half_cups
#print axioms LocalBrauerComparison.from_integral_cocycle
#print axioms CyclicCups.of_conjugate
#print axioms outside_from_cups
#print axioms cross_from_cups
#print axioms cross_for_seed
end
end Seven.Tower.Pairing
