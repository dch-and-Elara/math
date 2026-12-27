import Tower.IsogenyGeometry
import Tower.PairingClasses

namespace Seven.Tower.Isogeny
open Seven.Tower.Primes.Data Polynomial
noncomputable section

private abbrev branchX (P : OddModel) (r : L) : P.Coord L :=
  algebraMap L[X] (P.Coord L) (X - C r)

private abbrev branchY (P : OddModel) : P.Coord L := QuadraticAlgebra.omega

/-- The ideal of the finite branch point on the odd affine model. -/
def branchIdeal (P : OddModel) (r : L) : Ideal (P.Coord L) :=
  Pairing.graphIdeal (branchX P r) (branchY P)

theorem OddModel.separable_L (P : OddModel) : (P.polynomial L).Separable := by
  rw [← P.map_polynomial (algebraMap ℚ L)]
  exact P.separable.map

private theorem graph_square_of_branch {R : Type*} [CommRing R] {x y D : R}
    (hy : y*y = x*D) (hc : IsCoprime x D) :
    Pairing.graphIdeal x y ^ 2 = Ideal.span {x} := by
  rw [pow_two]
  let I := Pairing.graphIdeal x y
  have hxI : x ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hyI : y ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hxx : x*x ∈ I*I := Ideal.mul_mem_mul hxI hxI
  have hyy : x*D ∈ I*I := hy ▸ Ideal.mul_mem_mul hyI hyI
  obtain ⟨a,b,hab⟩ := hc
  have hmem := Ideal.add_mem (I*I) (Ideal.mul_mem_left (I*I) a hxx)
    (Ideal.mul_mem_left (I*I) b hyy)
  have he : a*(x*x)+b*(x*D) = x := by linear_combination x*hab
  rw [he] at hmem
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem (I*I)).mpr hmem)
  change Pairing.graphIdeal x y * Pairing.graphIdeal x y ≤ Ideal.span {x}
  simp only [Pairing.graphIdeal,Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨v,hv,w,hw,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  · change w*w ∈ Ideal.span {x}
    rw [hy]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- The finite divisor of `X-r` is twice the branch point. -/
theorem branchIdeal_sq (P : OddModel) {r : L} (hr : (P.polynomial L).eval r = 0) :
    branchIdeal P r ^ 2 =
      Ideal.span {algebraMap L[X] (P.Coord L) (X - C r)} := by
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (P.polynomial L).IsRoot r from hr)
  have hsep : ((X - C r) * q).Separable := hq ▸ P.separable_L
  let f := algebraMap L[X] (P.Coord L)
  have hy : branchY P * branchY P = branchX P r * f q := by
    rw [← map_mul f,← hq]
    have h := QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      (R := L[X]) (a := P.polynomial L) (b := 0)
    simpa only [map_zero,zero_mul,add_zero] using h
  exact graph_square_of_branch hy (hsep.isCoprime.map f)

private theorem branchX_ne (P : OddModel) (r : L) : branchX P r ≠ 0 := by
  intro h
  exact (monic_X_sub_C r).ne_zero (congrArg QuadraticAlgebra.re h)

private theorem branchIdeal_unit (P : OddModel) {r : L} (hr : (P.polynomial L).eval r = 0) :
    IsUnit (branchIdeal P r : Pairing.FracIdeal (P.Coord L)) :=
  (Pairing.invertible_of_opposite (branchX_ne P r) (by
    simpa only [pow_two] using branchIdeal_sq P hr)).1

/-- The affine ideal class represents the branch point relative to the unique
point at infinity on the smooth quintic model. -/
def branchClass (P : OddModel) {r : L} (hr : (P.polynomial L).eval r = 0) :
    GeomTwo P.geometric := by
  let I := branchIdeal P r
  have hI := branchIdeal_unit P hr
  refine ⟨Pairing.idealClass I hI, ?_⟩
  change (2:ℕ) • Pairing.idealClass I hI = 0
  have h : I * I ^ 1 = Ideal.span {branchX P r} := by
    simpa only [pow_one,pow_two,I] using branchIdeal_sq P hr
  simpa only [one_nsmul,two_nsmul] using
    Pairing.principal_product_class h (branchX_ne P r) hI hI

def branchPoint {P : OddModel} {A : Type} [Field A] [Algebra ℚ A]
    (R : QuarticRoots P A) (i : PairIndex) : GeomTwo P.geometric :=
  branchClass P (R.root i)

private theorem branchIdeal_map (P : OddModel) (g : Absolute) (r : L) :
    (branchIdeal P r).map (P.baseChange g.toRingEquiv.toRingHom) =
      branchIdeal P (g r) := by
  let f := g.toRingEquiv.toRingHom
  have hx : P.baseChange f (branchX P r) = branchX P (g r) := by
    apply QuadraticAlgebra.ext
    · change (X - C r).map f = X - C (g r)
      simp [f]
    · exact Polynomial.map_zero f
  have hy : P.baseChange f (branchY P) = branchY P := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_zero f
    · exact Polynomial.map_one f
  change (branchIdeal P r).map (P.baseChange f) = _
  simp only [branchIdeal,Pairing.graphIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_singleton,hx,hy]

private theorem compare_idealClass {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    {I : Ideal R} {J : Ideal S} (h : I.map f = J)
    (hI : IsUnit (I : Pairing.FracIdeal R)) (hJ : IsUnit (J : Pairing.FracIdeal S)) :
    (ClassGroup.map f hf).toAdditive (Pairing.idealClass I hI) = Pairing.idealClass J hJ := by
  subst J
  exact Pairing.map_idealClass f hf I hI hJ

/-- Action on the actual affine branch ideals agrees with the embedding labels. -/
theorem branchPoint_action {P : OddModel} {A : Type} [Field A] [Algebra ℚ A]
    (R : QuarticRoots P A) (g : Absolute) (i : PairIndex) :
    actTwo P.geometric g (branchPoint R (preimageIndex R.label g i)) = branchPoint R i := by
  let j := preimageIndex R.label g i
  have h : g (R.label j R.theta) = R.label i R.theta := by
    rw [preimageIndex_apply R.label g i R.theta, g.apply_symm_apply]
  have hm := (branchIdeal_map P g (R.label j R.theta)).trans (congrArg (branchIdeal P) h)
  apply Subtype.ext
  exact compare_idealClass _ _ hm (branchIdeal_unit P (R.root j))
    (branchIdeal_unit P (R.root i))

end
end Seven.Tower.Isogeny
