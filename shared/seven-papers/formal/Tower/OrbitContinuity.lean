import Tower.GeometricPoints

namespace Seven.Tower.Jacobian

open Primes.Data Filter
open scoped Topology nonZeroDivisors

noncomputable section

private theorem scalar_orbit_lc (x : L) : IsLocallyConstant fun g : Absolute => g x := by
  let E := (FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set L)).toIntermediateField
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
  have he : (fun g : Absolute => g x) =
      (fun τ : Gal(E/ℚ) => (τ y : L)) ∘ AlgEquiv.restrictNormalHom (K₁ := L) E := by
    funext g
    exact (AlgEquiv.restrictNormal_apply E g y).symm
  rw [he]
  exact (IsLocallyConstant.of_discrete _).comp_continuous
    (InfiniteGalois.restrictNormalHom_continuous E)

private theorem polynomial_orbit_lc (p : Polynomial L) :
    IsLocallyConstant (fun g : Absolute => p.map g.toRingEquiv.toRingHom) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hs : ∀ᶠ h in 𝓝 g, ∀ i ∈ p.support, (h : Absolute) (p.coeff i) = g (p.coeff i) :=
    (eventually_all_finset p.support).mpr fun i _ => (scalar_orbit_lc (p.coeff i)).eventually_eq g
  filter_upwards [hs] with h hh
  ext i
  simp only [Polynomial.coeff_map]
  by_cases hi : i ∈ p.support
  · exact hh i hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private abbrev R := Coord L
private abbrev Q := FractionRing R

private abbrev coordinateMap (g : Absolute) : R →+* R :=
  baseChange g.toRingEquiv.toRingHom

private abbrev fractionMap (g : Absolute) : Q →+* Q :=
  IsFractionRing.map (injective g.toRingEquiv.toRingHom)

private theorem coordinate_orbit_lc (a : R) : IsLocallyConstant fun g => coordinateMap g a := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(polynomial_orbit_lc a.re).eventually_eq g,
    (polynomial_orbit_lc a.im).eventually_eq g] with h hr hi
  exact QuadraticAlgebra.ext hr hi

private theorem fraction_orbit_lc (z : Q) : IsLocallyConstant fun g => fractionMap g z := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R z
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(coordinate_orbit_lc a).eventually_eq g,
    (coordinate_orbit_lc b).eventually_eq g] with h ha hb
  simp only [map_div₀, IsFractionRing.map, IsLocalization.map_eq, ha, hb]

private theorem span_mapped_span (g : Absolute) (S : Set Q) :
    Submodule.span R (fractionMap g '' (Submodule.span R S : Set Q)) =
    Submodule.span R (fractionMap g '' S) := by
  refine Submodule.span_eq_span ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    refine Submodule.span_induction (fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩)
      (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy) ?_ hz
    intro a x _ hx
    rw [show fractionMap g (a • x) = coordinateMap g a • fractionMap g x from
      IsLocalization.map_smul _ _ _]
    exact Submodule.smul_mem _ _ hx
  · rintro _ ⟨z,hz,rfl⟩
    exact Submodule.subset_span ⟨z,Submodule.subset_span hz,rfl⟩

/-- The Krull-topology orbit of a geometric class is locally constant.
An invertible fractional ideal has finitely many generators, and their
images determine the extended ideal and hence its class. -/
theorem orbit_lc (x : Pic L) : IsLocallyConstant fun g : Absolute => geometric.act g x := by
  change IsLocallyConstant (Additive.ofMul ∘
    fun g => ClassGroup.map (coordinateMap g) (injective g.toRingEquiv.toRingHom) x.toMul)
  apply IsLocallyConstant.comp ?_ Additive.ofMul
  induction x.toMul using QuotientGroup.induction_on with
  | H I =>
    obtain ⟨S,hS⟩ := FractionalIdeal.fg_unit I
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hs : ∀ᶠ h in 𝓝 g, ∀ z ∈ S, fractionMap h z = fractionMap g z :=
      (eventually_all_finset S).mpr fun z _ => (fraction_orbit_lc z).eventually_eq g
    filter_upwards [hs] with h hh
    simp only [ClassGroup.map_quotientMk]
    refine congrArg (QuotientGroup.mk (s := (toPrincipalIdeal R Q).range)) (Units.ext ?_)
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      FractionalIdeal.extendedHom'_apply]
    rw [← FractionalIdeal.coeToSubmodule_inj, FractionalIdeal.coeToSubmodule_extended_eq_span,
      FractionalIdeal.coeToSubmodule_extended_eq_span]
    change Submodule.span R (fractionMap h '' ((I : Submodule R Q) : Set Q)) =
      Submodule.span R (fractionMap g '' ((I : Submodule R Q) : Set Q))
    rw [← hS,span_mapped_span,span_mapped_span,Set.image_congr hh]

#print axioms orbit_lc

end
end Seven.Tower.Jacobian
