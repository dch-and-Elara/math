import Descent.GlobalImage

namespace Seven.Descent.Global

open NumberField
noncomputable section

variable {a : Side}

theorem integral_representative (c : Sq (K a)) :
    ∃ x : O a, x ≠ 0 ∧ image x = c := by
  obtain ⟨u,rfl⟩ := quotient_sq_surjective _ c
  obtain ⟨b,d,hd,he⟩ := IsFractionRing.div_surjective (O a) u.val
  let f := algebraMap (O a) (K a)
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hf : f d ≠ 0 := (map_ne_zero_iff f hi).mpr hd'
  have hb : b ≠ 0 := by
    intro h
    rw [h,map_zero,zero_div] at he
    exact u.ne_zero he.symm
  refine ⟨b*d,mul_ne_zero hb hd',?_⟩
  change cl (f (b*d)) = _
  rw [map_mul,(div_eq_iff hf).mp he,mul_assoc,cl_mul u.ne_zero (mul_ne_zero hf hf),
    cl_mul hf hf,sq_id,mul_one,cl_unit]

theorem even_square {x g : O a} (_hx : x ≠ 0) (hg : Prime g) (hc : image x = 1) :
    Even (multiplicity g x) := by
  obtain ⟨z,hz⟩ := integral_square hc
  rw [hz,← sq,multiplicity_pow hg,two_mul]
  exact ⟨_,rfl⟩

theorem even_class {x y g : O a} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : Prime g) (he : image x = image y) :
    Even (multiplicity g x) ↔ Even (multiplicity g y) := by
  have hc : image (x*y) = 1 := by rw [img_mul hx hy,he,sq_id]
  have hm := even_square (mul_ne_zero hx hy) hg hc
  rw [multiplicity_mul hg (FiniteMultiplicity.of_not_isUnit hg.not_isUnit (mul_ne_zero hx hy)),
    Nat.even_add] at hm
  exact hm

def Unramified (p : ℕ) (c : Sq (K a)) :=
  ∀ x : O a, x ≠ 0 → image x = c → ∀ g : O a, Prime g → g ∣ (p : O a) →
    Even (multiplicity g x)

theorem below {g : O a} (hg : Prime g) : ∃ p : ℕ, p.Prime ∧ g ∣ (p : O a) := by
  let I := ideal g
  have hp := (maximal hg).isPrime
  have hn : Ideal.absNorm I ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hg.ne_zero)
  let l := (Ideal.absNorm I).primeFactorsList
  have hm : (l.map (fun n : ℕ => (n : O a))).prod ∈ I := by
    rw [← Nat.cast_list_prod,show l.prod = Ideal.absNorm I from Nat.prod_primeFactorsList hn]
    exact Ideal.absNorm_mem I
  obtain ⟨b,hb,hmem⟩ := (hp.multiset_prod_mem_iff_exists_mem
    (↑(l.map (fun n : ℕ => (n : O a))))).mp hm
  obtain ⟨p,hpl,rfl⟩ := List.mem_map.mp hb
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hpl,Ideal.mem_span_singleton.mp hmem⟩

theorem good_tests {ps : List ℕ} (hs : Valid ps) (c : Sq (K a)) :
    Supported ps c ↔ ∀ p : ℕ, p.Prime → p ∉ ps → Unramified p c := by
  constructor
  · rintro ⟨x,hx,he,hv⟩ p hp hout y hy hyc g hg hd
    apply (even_class hx hy hg (he.trans hyc.symm)).mp
    apply hv g hg
    intro q hq hqg
    have cp := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ q by
      rw [Nat.dvd_prime (rational_prime (hs.subset q hq))]
      rintro (h|rfl)
      · exact hp.ne_one h
      · exact hout hq)
    have hc : IsCoprime (p : O a) (q : O a) := by
      simpa only [map_natCast] using cp.isCoprime.map (Int.castRingHom (O a))
    exact hg.not_isUnit (hc.isUnit_of_dvd' hd hqg)
  · intro h
    obtain ⟨x,hx,he⟩ := integral_representative c
    refine ⟨x,hx,he,fun g hg ho => ?_⟩
    obtain ⟨p,hp,hd⟩ := below hg
    exact h p hp (fun h => ho p h hd) x hx he g hg hd

/-- Projection of the square-norm kernel in the product with the rational factor. -/
def normProjection (N : Sq (K a) →* Sq ℚ) :
    {w : Sq ℚ × Sq (K a) // w.1 * N w.2 = 1} ≃ Sq (K a) where
  toFun w := w.val.2
  invFun c := ⟨(N c,c),sq_id _⟩
  left_inv w := Subtype.ext (Prod.ext ((sq_eq _ _).mp w.property).symm rfl)
  right_inv _ := rfl

def normMap (a : Side) : Sq (K a) →* Sq ℚ :=
  QuotientGroup.lift (powMonoidHom (α := (K a)ˣ) 2).range
    ((quotient ℚ).comp (Units.map (Algebra.norm ℚ (S := K a)))) (by
      rintro _ ⟨v,rfl⟩
      rw [MonoidHom.mem_ker,show (powMonoidHom (α := (K a)ˣ) 2) v = v^2 from rfl,
        map_pow,sq,sq_id])

theorem normMap_cl (x : K a) (h : x ≠ 0) : normMap a (cl x) = cl (Algebra.norm ℚ x) := by
  let u := Units.mk0 x h
  change normMap a (cl u.val) = cl (Units.map (Algebra.norm ℚ (S := K a)) u).val
  rw [cl_unit,cl_unit]
  rfl

def project (a : Side) := normProjection (normMap a)

#print axioms good_tests
#print axioms project

end
end Seven.Descent.Global
