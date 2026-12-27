import Tower.PairingEvaluation
import Tower.PairingTotals

namespace Seven.Tower.Pairing
open Seven.Mumford
noncomputable section

variable {K : Type*} [Field K]

/-- Numerator of the local formula is evaluation on the Galois translate
of the second divisor. The second cup evaluates its differential at the
local trivializing divisor. Division by the global cochain uses the same
sign convention as Poonen–Stoll §3.2. -/
def halfCups (k kbar R z zbar : K) (g h : Bits) : K :=
  ((if g.2 then kbar else k) ^ (bit g.1 * bit h.2)) /
    (R ^ (bit g.2 * bit h.2) * cochain z zbar g h)

theorem half_cups_ratio {k kbar R z zbar : K}
    (hk : k ≠ 0) (hr : R ≠ 0) (hzb : zbar ≠ 0)
    (hp : k*kbar = z*zbar) (g h : Bits) :
    halfCups k kbar R z zbar g h =
      (k/z) ^ (bit g.1 * (1-2*bit g.2) * bit h.2) * R ^ (-(bit g.2 * bit h.2)) := by
  have he : kbar/zbar = (k/z)⁻¹ := by
    rw [inv_div]
    apply (div_eq_div_iff hzb hk).mpr
    simpa only [mul_comm kbar k] using hp
  obtain ⟨a,b⟩ := g
  obtain ⟨c,d⟩ := h
  cases a <;> cases b <;> cases d <;>
    simp [halfCups, bit, cochain, epsilon, div_eq_mul_inv]
  field_simp [hk,hr,hzb]
  simpa only [mul_comm kbar k,mul_comm zbar z] using hp

/-- Changing the raw Poonen–Stoll representative by the explicit trace
coboundary leaves a cyclic representative with parameter C. -/
theorem half_cups_cyclic_at (σ : K ≃+* K) {k kbar R z zbar C : K}
    (hk : k ≠ 0) (hr : R ≠ 0) (hz : z ≠ 0) (hzb : zbar ≠ 0)
    (hp : k*kbar = z*zbar)
    (hC : C = (1+k/z)*(1+kbar/zbar)/R) (hCn : C ≠ 0)
    (g h : Bits) (ha : σ (k/z) = if swaps g then kbar/zbar else k/z) :
    halfCups k kbar R z zbar g h *
      (σ ((1+k/z) ^ bit h.2) * (1+k/z) ^ bit g.2 / (1+k/z) ^ bit (xor g h).2) =
    C ^ (bit g.2 * bit h.2) := by
  have he : kbar/zbar = (k/z)⁻¹ := by
    rw [inv_div]
    apply (div_eq_div_iff hzb hk).mpr
    simpa only [mul_comm kbar k] using hp
  have ht : k/z ≠ 0 := div_ne_zero hk hz
  have hs : 1+k/z ≠ 0 := by
    intro h
    exact hCn (by simp [hC,h])
  rw [half_cups_ratio hk hr hzb hp]
  convert trace_reduction_at σ ht hs hr g h (by rw [ha,he]) using 1
  rw [hC,he]

theorem half_cups_cyclic (σ : Bits → K ≃+* K) {k kbar R z zbar C : K}
    (hk : k ≠ 0) (hr : R ≠ 0) (hz : z ≠ 0) (hzb : zbar ≠ 0)
    (hp : k*kbar = z*zbar)
    (hC : C = (1+k/z)*(1+kbar/zbar)/R) (hCn : C ≠ 0)
    (ha : ∀ g, σ g (k/z) = if swaps g then kbar/zbar else k/z) (g h : Bits) :
    halfCups k kbar R z zbar g h *
      (σ g ((1+k/z) ^ bit h.2) * (1+k/z) ^ bit g.2 / (1+k/z) ^ bit (xor g h).2) =
    C ^ (bit g.2 * bit h.2) :=
  half_cups_cyclic_at (σ g) hk hr hz hzb hp hC hCn g h (ha g)

/-- Common-character case or the dyadic conjugate-factor case. Evaluation
of the differential at E and the denominator on the conjugate divisor
combine to an actual quadratic norm. -/
theorem conjugate_cups_cyclic (d : K) (N z h : Kˣ)
    (R : (QuadraticAlgebra K d 0)ˣ) :
    normClass d ((N/(h^2*(Units.map QuadraticAlgebra.norm R)))/z) = normClass d (N/z) := by
  rw [div_div]
  exact conjugate_norm_class d N z h R

/-- Differential of the constant-coefficient global trivialization for −79. -/
theorem rational_global_coboundary (σ : Bits → K ≃+* K) {z : K} (hz : z ≠ 0)
    (hfix : ∀ g, σ g z = z) (g h k : Bits) :
    σ g (z ^ (bit h.1 * bit k.2)) / z ^ (bit (xor g h).1 * bit k.2) *
      z ^ (bit g.1 * bit (xor h k).2) / z ^ (bit g.1 * bit h.2) = (z^2) ^ exp g h k := by
  rw [map_zpow₀,hfix,← zpow_sub₀ hz,← zpow_add₀ hz,← zpow_sub₀ hz,rational_exponents]
  simpa using (zpow_mul z (2 : ℤ) (exp g h k))

section Scalar
variable [Algebra ℚ K]

/-- At a root of either octic, the field expression used in the trace
coboundary is the exact polynomial whose p-adic digits are certified.
The extension element can lie in either factor at a split place. -/
theorem trace_of_scalar_relations {P : ScalarInput} {s : ScalarData} {m ω : K}
    (h : ScalarRelations P s m) (hω : ω^2 = algebraMap ℚ K (P.a*P.b)) :
    let z := algebraMap ℚ K P.z0 + ω*algebraMap ℚ K P.z1
    let zbar := algebraMap ℚ K P.z0 - ω*algebraMap ℚ K P.z1
    let k := QPoly.eval m s.k0 + ω*QPoly.eval m s.k1
    let kbar := QPoly.eval m s.k0 - ω*QPoly.eval m s.k1
    QPoly.eval m s.Cvalue = (1+k/z)*(1+kbar/zbar)/QPoly.eval m s.T := by
  dsimp only
  have hκ : algebraMap ℚ K P.kap ≠ 0 := fun e => h.kap_ne_zero ((algebraMap ℚ K).injective
    (e.trans (map_zero _).symm))
  have hz : (algebraMap ℚ K P.z0)^2 - algebraMap ℚ K (P.a*P.b)*(algebraMap ℚ K P.z1)^2 =
      algebraMap ℚ K P.kap := by simp only [ScalarInput.kap,map_sub,map_mul,map_pow]
  rw [trace_ratio _ _ _ _ _ _ _ ω hω hκ h.traceNorm hz]
  apply (eq_div_iff h.tUnit.ne_zero).mpr
  rw [h.cFormula]
  simp only [div_eq_mul_inv,map_ofNat,map_mul,map_inv₀]
  ring

theorem common_scalar_of_root (m : K) (hm : QPoly.eval m octic19 = 0) :
    QPoly.eval m scalarL =
      (quadratic (QPoly.eval m [-22]) (QPoly.eval m [-11])).resultant
        (BPoly.specialize m (BPoly.add (hExpression P1 n19) (BPoly.lift P3.V))) := by
  rw [← scalarL_checked.sound m hm]
  exact BPoly.eval_quadNorm_resultant m [-22] [-11]
    (BPoly.add (hExpression P1 n19) (BPoly.lift P3.V))

end Scalar

#print axioms half_cups_cyclic
#print axioms conjugate_cups_cyclic
#print axioms rational_global_coboundary
#print axioms trace_of_scalar_relations
#print axioms common_scalar_of_root
end
end Seven.Tower.Pairing
