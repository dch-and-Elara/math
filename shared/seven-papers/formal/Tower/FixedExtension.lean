import Tower.FixedArithmetic
import Mathlib.FieldTheory.Normal.Closure

namespace Seven.Tower.FixedField

open NumberField IntermediateField Seven.Descent Seven.Descent.FirstPair
open Seven.Tower.SignAction Seven.Tower.Primes.Data
noncomputable section

abbrev single (x : L) : FieldInClosure := IntermediateField.adjoin ℚ ({x} : Set L)

theorem mem_single (x : L) : x ∈ single x :=
  subset_adjoin ℚ ({x} : Set L) rfl

/-- Standard unramified-extension rules in a fixed algebraic closure.
The square-root rule is the odd-residue-characteristic unit case. -/
structure RamificationRules : Prop where
  cyclotomic : ∀ {m p : ℕ} {z : L}, 0 < m → IsPrimitiveRoot z m → p.Prime →
    ¬ p ∣ m → Unramified (single z) p
  quadraticUnit : ∀ {k : Type} [Field k] [NumberField k] (j : k →ₐ[ℚ] L)
    (x : 𝓞 k) (r : L) (p : ℕ), r^2 = j x.val → p.Prime → p ≠ 2 →
    ¬ (p:ℤ) ∣ Algebra.norm ℤ x → Unramified j.fieldRange p →
    Unramified (j.fieldRange ⊔ single r) p
  compositum : ∀ (A B : FieldInClosure) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    {p : ℕ}, p.Prime → Unramified A p → Unramified B p → Unramified (A ⊔ B) p
  normalClosure : ∀ (A : FieldInClosure) [FiniteDimensional ℚ A]
    {p : ℕ}, p.Prime → Unramified A p → Unramified (normalClosure ℚ A L) p

def sqrtOf (ι : K →ₐ[ℚ] L) (x : 𝓞 K) : IntClosure := by
  let h := IsAlgClosed.exists_pow_nat_eq (ι x.val) (by decide : 0 < 2)
  exact ⟨h.choose,IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [h.choose_spec]; exact inject_integral ι x.property)⟩

theorem sqrtOf_sq (ι : K →ₐ[ℚ] L) (x : 𝓞 K) : (sqrtOf ι x)^2 = value ι x :=
  Subtype.ext (IsAlgClosed.exists_pow_nat_eq (ι x.val) (by decide : 0 < 2)).choose_spec

def cyclotomicRoot : L := by
  let _ : NeZero modulus := ⟨modulus_pos.ne'⟩
  exact (HasEnoughRootsOfUnity.exists_isPrimitiveRoot L modulus).choose

theorem cyclotomicRoot_primitive : IsPrimitiveRoot cyclotomicRoot modulus := by
  let _ : NeZero modulus := ⟨modulus_pos.ne'⟩
  exact (HasEnoughRootsOfUnity.exists_isPrimitiveRoot L modulus).choose_spec

def cyclotomicField : FieldInClosure := single cyclotomicRoot

instance : FiniteDimensional ℚ cyclotomicField := by
  unfold cyclotomicField
  infer_instance

def root19 : IntClosure :=
  ⟨cyclotomicRoot^(modulus/19),IsIntegral.of_pow
    (n := 19) (by decide) (by
      rw [← pow_mul,show modulus/19*19 = modulus by decide,cyclotomicRoot_primitive.pow_eq_one]
      exact isIntegral_one)⟩

theorem root19_primitive : IsPrimitiveRoot root19 19 := by
  apply IsPrimitiveRoot.of_map_of_injective (f := IntClosure.val) _ Subtype.val_injective
  change IsPrimitiveRoot (cyclotomicRoot^(modulus/19)) 19
  have h := cyclotomicRoot_primitive.pow_of_dvd (p := modulus/19) (by decide) (by decide)
  rwa [show modulus/(modulus/19) = 19 by decide] at h

theorem root19_mem : root19.val ∈ cyclotomicField := by
  change cyclotomicRoot^(modulus/19) ∈ single cyclotomicRoot
  exact pow_mem (mem_single cyclotomicRoot) (modulus/19)

def radicalField (ι : K →ₐ[ℚ] L) : List (𝓞 K) → FieldInClosure
  | [] => ι.fieldRange
  | x::xs => (ι.fieldRange ⊔ single (sqrtOf ι x).val) ⊔ radicalField ι xs

instance (ι : K →ₐ[ℚ] L) (xs : List (𝓞 K)) : FiniteDimensional ℚ (radicalField ι xs) := by
  induction xs with
  | nil => exact range_finite ι
  | cons x xs ih =>
    change FiniteDimensional ℚ
      ((ι.fieldRange ⊔ single (sqrtOf ι x).val) ⊔ radicalField ι xs : FieldInClosure)
    infer_instance

theorem base_le_radicals (ι : K →ₐ[ℚ] L) (xs : List (𝓞 K)) :
    ι.fieldRange ≤ radicalField ι xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact le_sup_left.trans le_sup_left

theorem sqrt_mem_radicals (ι : K →ₐ[ℚ] L) {xs : List (𝓞 K)} {x : 𝓞 K} (h : x ∈ xs) :
    (sqrtOf ι x).val ∈ radicalField ι xs := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_sup_right.trans le_sup_left : single (sqrtOf ι x).val ≤ radicalField ι (x::as))
        (mem_single _)
    · exact (le_sup_right : radicalField ι as ≤ radicalField ι (a::as)) (ih h)

theorem radicals_unramified (T : RamificationRules) (ι : K →ₐ[ℚ] L)
    (xs : List (𝓞 K)) {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hbase : Unramified ι.fieldRange p)
    (hn : ∀ x ∈ xs, ¬ (p:ℤ) ∣ Algebra.norm ℤ x) : Unramified (radicalField ι xs) p := by
  induction xs with
  | nil => exact hbase
  | cons x xs ih =>
    exact T.compositum _ _ hp (T.quadraticUnit ι x _ _ (congrArg Subtype.val (sqrtOf_sq ι x))
      hp h₂ (hn x (by simp)) hbase) (ih (fun y hy => hn y (by simp [hy])))

def fixedRadicands : List (𝓞 K) := (33:𝓞 K) :: radicands

theorem fixed_norm_unit {p : ℕ} (hp : p.Prime) (hf : NewPrime p) {x : 𝓞 K}
    (hx : x ∈ fixedRadicands) : ¬ (p:ℤ) ∣ Algebra.norm ℤ x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · change ¬ (p:ℤ) ∣ Algebra.norm ℤ ((33:ℕ):𝓞 K)
    rw [norm_nat,← Nat.cast_pow,Int.natCast_dvd_natCast]
    intro h
    exact prime_not_dvd_modulus hp hf ((hp.dvd_of_dvd_pow h).trans (by decide : 33 ∣ modulus))
  · exact radicand_norm_unit hp hf hx

def compositum (ι : K →ₐ[ℚ] L) (R : FieldInClosure) : FieldInClosure :=
  (R ⊔ cyclotomicField) ⊔ radicalField ι fixedRadicands

instance (ι : K →ₐ[ℚ] L) (R : FieldInClosure) [FiniteDimensional ℚ R] :
    FiniteDimensional ℚ (compositum ι R) := by
  unfold compositum cyclotomicField
  infer_instance

def normalField (ι : K →ₐ[ℚ] L) (R : FieldInClosure) : FieldInClosure :=
  normalClosure ℚ (compositum ι R) L

instance (ι : K →ₐ[ℚ] L) (R : FieldInClosure) [FiniteDimensional ℚ R] :
    FiniteDimensional ℚ (normalField ι R) := by
  unfold normalField
  infer_instance

instance (ι : K →ₐ[ℚ] L) (R : FieldInClosure) : IsGalois ℚ (normalField ι R) := by
  unfold normalField
  infer_instance

theorem ray_le_normal (ι : K →ₐ[ℚ] L) (R : FieldInClosure) : R ≤ normalField ι R :=
  (le_sup_left.trans le_sup_left : R ≤ compositum ι R).trans (le_normalClosure _)

theorem cyclo_le_normal (ι : K →ₐ[ℚ] L) (R : FieldInClosure) :
    cyclotomicField ≤ normalField ι R :=
  (le_sup_right.trans le_sup_left : cyclotomicField ≤ compositum ι R).trans (le_normalClosure _)

theorem radicals_le_normal (ι : K →ₐ[ℚ] L) (R : FieldInClosure) :
    radicalField ι fixedRadicands ≤ normalField ι R :=
  (le_sup_right : radicalField ι fixedRadicands ≤ compositum ι R).trans (le_normalClosure _)

theorem incl_mem_normal (ι : K →ₐ[ℚ] L) (R : FieldInClosure) (x : K) :
    ι x ∈ normalField ι R :=
  ((base_le_radicals ι _).trans (radicals_le_normal ι R)) ⟨x,rfl⟩

theorem normal_unramified (T : RamificationRules) (ι : K →ₐ[ℚ] L)
    (R : FieldInClosure) [FiniteDimensional ℚ R]
    (hR : ∀ p, p.Prime → ¬p ∣ modulus → Unramified ι.fieldRange p → Unramified R p)
    {p : ℕ} (hp : p.Prime) (h : NewPrime p) : Unramified (normalField ι R) p := by
  have hm := prime_not_dvd_modulus hp h
  have hb := base_unramified ι hp h
  exact T.normalClosure _ hp (T.compositum (R ⊔ cyclotomicField) _ hp
    (T.compositum R cyclotomicField hp (hR p hp hm hb)
      (T.cyclotomic modulus_pos cyclotomicRoot_primitive hp hm))
    (radicals_unramified T ι _ hp (new_odd h) hb (fun _ hx => fixed_norm_unit hp h hx)))

theorem old_generator_roots (ι : K →ₐ[ℚ] L) (R : FieldInClosure)
    {ps : List ℕ} (hp : ps ⊆ oldSupport) :
    ∀ x ∈ Global.generators .B ps, ∃ r : IntClosure, r.val ∈ normalField ι R ∧ r^2 = value ι x :=
  fun x hx => ⟨sqrtOf ι x,radicals_le_normal ι R
    (sqrt_mem_radicals ι (List.mem_cons_of_mem _ (generator_subset hp hx))),sqrtOf_sq ι x⟩

theorem old_squareclass_roots (ι : K →ₐ[ℚ] L) (R : FieldInClosure)
    {ps : List ℕ} (hs : Global.Valid ps) (hp : ps ⊆ oldSupport)
    (x : 𝓞 K) (hx : Global.Supported ps (Global.image (a := .B) x)) :
    ∃ r : IntClosure, r.val ∈ normalField ι R ∧ r^2 = value ι x :=
  root_of_squareclass ι (incl_mem_normal ι R) hs (old_generator_roots ι R hp) x hx

end
end Seven.Tower.FixedField
