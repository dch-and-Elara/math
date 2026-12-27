import Tower.PairingGoodPlaces
import Tower.PairingNormClass

/-! Vanishing of the algebraic local representatives at split characters and
of the unit cyclic class at good odd primes. -/
namespace Seven.Tower.Pairing
noncomputable section

section Split
variable {K : Type*} [Field K]

theorem cochain_split_left (z w : K) (g h : Bits) (ha : g.1 = false) :
    cochain z w g h = 1 := by simp [cochain,epsilon,bit,ha]

theorem cochain_split_right (z w : K) (g h : Bits) (hb : h.2 = false) :
    cochain z w g h = 1 := by simp [cochain,epsilon,bit,hb]

/-- In normalized local cochains, a split first character uses zero for the
trivializing divisor. A split second character kills both right inputs. -/
theorem split_local_formula (z w rightEval leftEval correction : K) (g h : Bits)
    (hzero : g.1 = false → leftEval = 1 ∧ correction = 1)
    (hs : g.1 = false ∨ h.2 = false) :
    (rightEval ^ (bit g.1 * bit h.2)) /
      ((leftEval*correction) ^ bit h.2 * cochain z w g h) = 1 := by
  rcases hs with ha|hb
  · simp [(hzero ha).1,(hzero ha).2,ha,bit,cochain_split_left _ _ _ _ ha]
  · simp [hb,bit,cochain_split_right _ _ _ _ hb]

end Split

section Unramified
variable {p : ℕ} [Fact p.Prime]

/-- A fixed integral unit in the quadratic algebra descends to a unit in
the base valuation ring. Only 2-torsion-freeness of the base ring is used. -/
theorem fixed_integral_unit (d : ℤ_[p]) (z : (QuadraticAlgebra ℤ_[p] d 0)ˣ)
    (h : star (z : QuadraticAlgebra ℤ_[p] d 0) = (z : QuadraticAlgebra ℤ_[p] d 0)) :
    ∃ u : ℤ_[p]ˣ, (z : QuadraticAlgebra ℤ_[p] d 0) =
      algebraMap ℤ_[p] _ (u : ℤ_[p]) := by
  let q : QuadraticAlgebra ℤ_[p] d 0 := z
  have hi : -q.im = q.im := by
    exact (QuadraticAlgebra.im_star q).symm.trans (congrArg QuadraticAlgebra.im h)
  have him : q.im = 0 := by
    have he : 2 * q.im = 0 := by linear_combination -hi
    have hn : (2 : ℤ_[p]) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp he).resolve_left hn
  have he : q = algebraMap ℤ_[p] (QuadraticAlgebra ℤ_[p] d 0) q.re := by
    ext <;> simp [him]
  have nunit : IsUnit (QuadraticAlgebra.norm q) := z.isUnit.map QuadraticAlgebra.norm
  rw [he,QuadraticAlgebra.norm_algebraMap] at nunit
  have u : IsUnit q.re := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp nunit
  exact ⟨u.unit,by rw [IsUnit.unit_spec]; exact he⟩

/-- On an unramified chart, the normalized extension-valued unit cocycle
has trivial norm class at every odd prime. The value at (τ,τ) is fixed by
τ, as follows by applying the two-cocycle identity to (τ,τ,τ). -/
theorem good_cyclic_cocycle (hp : p ≠ 2) (d : ℤ_[p]) (hd : IsUnit d)
    (value : Bool → Bool → (QuadraticAlgebra ℤ_[p] d 0)ˣ)
    (hzero : ∀ a, value false a = 1 ∧ value a false = 1)
    (hcocycle : ∀ a b c : Bool,
      (if a then star (value b c : QuadraticAlgebra ℤ_[p] d 0)
       else (value b c : QuadraticAlgebra ℤ_[p] d 0)) * value a (b ^^ c) =
        value (a ^^ b) c * (value a b : QuadraticAlgebra ℤ_[p] d 0)) :
    ∃ u : ℤ_[p]ˣ,
      (value true true : QuadraticAlgebra ℤ_[p] d 0) = algebraMap _ _ (u : ℤ_[p]) ∧
      normClass (d : ℚ_[p])
        (Units.mk0 ((u : ℤ_[p]) : ℚ_[p]) (PadicInt.coe_ne_zero.mpr u.ne_zero)) = 1 := by
  have hf : star (value true true : QuadraticAlgebra ℤ_[p] d 0) = value true true := by
    simpa [(hzero true).1,(hzero true).2] using hcocycle true true true
  obtain ⟨u,hu⟩ := fixed_integral_unit d _ hf
  exact ⟨u,hu,normClass_unit_at_good_place hp d u hd u.isUnit⟩

end Unramified

#print axioms split_local_formula
#print axioms good_cyclic_cocycle
end
end Seven.Tower.Pairing
