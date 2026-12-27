import Tower.UniformCharacters

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global NumberField
noncomputable section

def fixedPrimes : List ℕ := [2,3,11,71,19,79,85121]
def normBasis : List ℚ := [-1,2,3,11,71]

def normTest (a : Side) (x : O a) : Bool :=
  (products normBasis).any (fun t => decide (IsSquare ((x : K a).norm.norm / t)))

/-- The old norms have even valuations over 19, 79 and 85121, on both
sides. Check the exact norm of each integral generator of the largest
old support, then restrict to the support of any of the four twists. -/
lemma norm_test_all (a : Side) : (generators a fixedPrimes).all (normTest a) = true := by
  cases a <;> decide +kernel

lemma cl_products {xs : List ℚ} (h : ∀ x ∈ xs, x ≠ 0) {t : ℚ} (ht : t ∈ products xs) :
    t ≠ 0 ∧ cl t ∈ products (xs.map cl) := by
  induction xs generalizing t with
  | nil =>
    have e : t = 1 := by simpa [products] using ht
    subst t
    simp [products,cl_one]
  | cons a l ih =>
    have rest : ∀ x ∈ l, x ≠ 0 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_append.mp ht with he | he
    · obtain ⟨hn,hc⟩ := ih rest he
      exact ⟨hn,List.mem_append_left _ hc⟩
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
      obtain ⟨hn,hc⟩ := ih rest hb
      have ha := h a (by simp)
      rw [← eq,cl_mul ha hn]
      exact ⟨mul_ne_zero ha hn,List.mem_append_right _ (List.mem_map.mpr ⟨_,hc,rfl⟩)⟩

lemma old_norm_mem {a : Side} {ps : List ℕ} (hs : Valid ps)
    (sub : ∀ p ∈ ps, p ∈ fixedPrimes) (x : O a) (hx : x ∈ generators a ps) :
    normMap a (image x) ∈ products (normBasis.map cl) := by
  have hm : x ∈ generators a fixedPrimes := by
    rcases List.mem_append.mp hx with hu | hh
    · exact List.mem_append_left _ hu
    · obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hh
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,sub p hp,hx⟩)
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp (norm_test_all a) x hm)
  have base_ne : ∀ q ∈ normBasis, q ≠ 0 := by
    intro q h
    simp [normBasis] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨tn,tc⟩ := cl_products base_ne ht
  have nz : (x : K a) ≠ 0 := fun e => gen_ne hs hx (RingOfIntegers.ext e)
  have eq : Algebra.norm ℚ (x : K a) = t * ((x : K a).norm.norm / t) := by
    rw [← Algebra.coe_norm_int,norm]
    field_simp
  have dn : (x : K a).norm.norm / t ≠ 0 := by
    intro h
    rw [h,mul_zero] at eq
    exact (Algebra.norm_ne_zero_iff.mpr nz) eq
  change normMap a (cl (x : K a)) ∈ _
  rw [normMap_cl _ nz,eq,cl_mul tn dn,(cl_eq _).mpr (of_decide_eq_true h),mul_one]
  exact tc

lemma old_norm_agreement {a : Side} {ps : List ℕ} (hs : Valid ps)
    (sub : ∀ p ∈ ps, p ∈ fixedPrimes) (ν ω : Sq ℚ →* Sign)
    (fixed : ∀ t ∈ normBasis, ν (cl t) = ω (cl t)) (y : Old a ps) :
    ν (normMap a y.val) = ω (normMap a y.val) := by
  change (ν.comp (normMap a)) y.val = (ω.comp (normMap a)) y.val
  apply old_agreement hs _ _ _ y
  intro x hx
  exact product_agreement ν ω (fun _ h => by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    rw [← eq]
    exact fixed t ht) (old_norm_mem hs sub x hx)

#print axioms old_norm_agreement
end
end Seven.Tower.Uniform
