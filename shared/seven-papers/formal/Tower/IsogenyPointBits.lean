import Tower.IsogenyGeometry

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Tower.Dual Seven.Tower.Norm
open Seven.Tower.Ambient (BranchBits Points factor mono full)
open Seven.Tower.Primes.Data Seven.Tower.RationalSites Polynomial
noncomputable section

/-- The four labelled embeddings form a single absolute Galois orbit.
Use the primitive branch coordinate to extend a conjugacy to the closure. -/
theorem branch_transitive (a : Side) (i j : PairIndex) :
    ∃ g : Absolute, preimageIndex (labels a) g i = j := by
  let t := theta a
  have hroot : aeval (labels a j t) (minpoly ℚ (labels a i t)) = 0 := by
    rw [minpoly.algHom_eq (labels a i) (labels a i).injective]
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root
    (Algebra.IsIntegral.isIntegral (labels a i t)).isAlgebraic hroot
  refine ⟨g,(labels a).injective ?_⟩
  let PB := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ t) (theta_generates a)
  apply PB.algHom_ext
  change labels a (preimageIndex (labels a) g i) t = labels a j t
  rw [preimageIndex_apply]
  exact (g.symm_apply_eq).mpr hg.symm

private def constantSigns (b : Bool) : Signs :=
  fromSigns (fun _ => if b then 1 else 0)

private theorem constantSigns_injective : Function.Injective constantSigns := by
  intro p q h
  have hh : (if p then (1 : Bit) else 0) = if q then 1 else 0 := by
    simpa only [constantSigns,read_from] using congrArg (fun s => readSign s (false,false)) h
  cases p <;> cases q <;> simp_all

private theorem permute_constant {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (g : Absolute) (b : Bool) :
    permute e g (constantSigns b) = constantSigns b := by
  simp [permute,constantSigns,read_from]

private theorem fixed_signs_constant (a : Side) (s : Signs)
    (hs : ∀ g, permute (labels a) g s = s) : ∃ b, constantSigns b = s := by
  have h (i : PairIndex) : readSign s i = readSign s (false,false) := by
    obtain ⟨g,hg⟩ := branch_transitive a (false,false) i
    have he := congrArg (fun t => readSign t (false,false)) (hs g)
    simpa [permute,read_from,hg] using he
  have reconstruct : fromSigns (readSign s) = s := by
    rcases s with ⟨⟨x,y⟩,⟨z,w⟩⟩
    rfl
  have values : ∀ t : Bit, t = 0 ∨ t = 1 := by decide +kernel
  rcases values (readSign s (false,false)) with h0 | h1
  · refine ⟨false,?_⟩
    rw [← reconstruct]
    exact congrArg fromSigns (funext fun i => (h i |>.trans h0).symm)
  · refine ⟨true,?_⟩
    rw [← reconstruct]
    exact congrArg fromSigns (funext fun i => (h i |>.trans h1).symm)

private def toGeometric {C : Coeff rational} (x : Two (Points C)) : GeomTwo C :=
  ⟨x.val.val,congrArg Subtype.val x.property⟩

private theorem toGeometric_injective {C : Coeff rational} :
    Function.Injective (toGeometric (C:=C)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : GeomTwo C => z.val) h))

private def constantPoint {C : Coeff rational} (a : Side) (W : WeilChart C (labels a)) (b : Bool) :
    Two (Points C) := by
  let x := W.bits.symm (constantSigns b)
  have hx : ∀ g, actTwo C g x = x := by
    intro g
    apply W.bits.injective
    rw [W.equivariant]
    exact (congrArg (permute (labels a) g) (W.bits.apply_symm_apply _)).trans
      ((permute_constant (labels a) g b).trans (W.bits.apply_symm_apply _).symm)
  exact ⟨⟨x.val,fun g => congrArg Subtype.val (hx g)⟩,Subtype.ext x.property⟩

private theorem constantPoint_signs {C : Coeff rational} (a : Side)
    (W : WeilChart C (labels a)) (b : Bool) :
    W.bits (toGeometric (constantPoint a W b)) = constantSigns b :=
  W.bits.apply_symm_apply _

/-- Over either quartic branch field the rational two-torsion has precisely
the all-zero and all-one Weil sign vectors. -/
def WeilChart.rationalTwo {C : Coeff rational} (a : Side) (W : WeilChart C (labels a)) :
    Bool ≃ Two (Points C) :=
  Equiv.ofBijective (constantPoint a W) ⟨by
    intro p q h
    apply constantSigns_injective
    rw [← constantPoint_signs a W p,← constantPoint_signs a W q,h],by
    intro x
    have hx (g : Absolute) : actTwo C g (toGeometric x) = toGeometric x :=
      Subtype.ext (x.val.property g)
    have h (g : Absolute) : permute (labels a) g (W.bits (toGeometric x)) =
        W.bits (toGeometric x) :=
      (W.equivariant g _).symm.trans (congrArg W.bits (hx g))
    obtain ⟨b,hb⟩ := fixed_signs_constant a _ h
    refine ⟨b,toGeometric_injective (W.bits.injective ?_)⟩
    exact (constantPoint_signs a W b).trans hb⟩

private def quarticDivisors (a : Side) (d : ℚ) (hd : d ≠ 0) :
    Bool ≃ {u : ℚ[X] // u.Monic ∧ u ∣ factor a d} := by
  have ne : factor a d ≠ 1 := by
    change monicQuartic a (C d) X ≠ 1
    rw [← monic_factor_minpoly a d hd]
    intro h
    have hg := scaled_theta_degree a d hd
    rw [h,natDegree_one] at hg
    contradiction
  let f : Bool → {u : ℚ[X] // u.Monic ∧ u ∣ factor a d} :=
    fun b => if b then ⟨_,mono a hd,dvd_refl _⟩ else ⟨1,monic_one,one_dvd _⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p q h
    have hh := congrArg Subtype.val h
    cases p <;> cases q <;> simp [f,ne,Ne.symm ne] at hh ⊢
  · rintro ⟨u,hm,hu⟩
    rcases full a hd u hm hu with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

def WeilChart.branchBits {C : Coeff rational} (a : Side) (W : WeilChart C (labels a))
    (d : ℚ) (hd : d ≠ 0) : BranchBits a d (Points C) :=
  ⟨(W.rationalTwo a).symm.trans (quarticDivisors a d hd)⟩

end
end Seven.Tower.Isogeny
