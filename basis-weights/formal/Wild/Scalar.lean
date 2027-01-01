import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

def scalars (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    [FiniteDimensional K L] (W : Submodule K E) : IntermediateField K L :=
  Algebra.IsAlgebraic.toIntermediateField {
    carrier := {a : L | ∀ x ∈ W, a • x ∈ W}
    add_mem' := fun ha hb x hx => by rw [add_smul]; exact W.add_mem (ha x hx) (hb x hx)
    zero_mem' := fun x _ => by simp
    one_mem' := fun x hx => by simpa
    mul_mem' := fun ha hb x hx => by rw [mul_smul]; exact ha _ (hb x hx)
    algebraMap_mem' := fun c x hx => by rw [algebraMap_smul]; exact W.smul_mem c hx }

omit [FiniteDimensional K E] in
theorem acts {W : Submodule K E} {a : L} (ha : a ∈ scalars L W) {x : E} (hx : x ∈ W) :
    a • x ∈ W := ha x hx

def over (F : IntermediateField K L) (W : Submodule K E) (h : F ≤ scalars L W) :
    Submodule F E where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' c _ hx := acts (h c.property) hx

theorem divides {F : IntermediateField K L} {W : Submodule K E}
    (h : F ≤ scalars L W) : finrank K F ∣ finrank K W :=
  by
    let : Module K (over F W h) := inferInstanceAs (Module K W)
    let : IsScalarTower K F (over F W h) :=
      ⟨fun a b x => Subtype.ext (smul_assoc a (b : L) (x : E))⟩
    exact ⟨_, (finrank_mul_finrank K F (over F W h)).symm⟩

def ray (K : Type*) [Field K] [Module K E]
    (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : E) : L →ₗ[K] E :=
  { toFun := fun a => a • x
    map_add' := fun a b => add_smul a b x
    map_smul' := fun a b => smul_assoc a b x }


theorem maxNat {α : Type*} (P : α → Prop) (f : α → ℕ) {M : ℕ}
    (bd : ∀ x, P x → f x ≤ M) (ne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  classical
  let Q := fun n => ∃ x, P x ∧ f x = n
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,he⟩ := Nat.findGreatest_spec (P := Q) (bd x hx) ⟨x,hx,rfl⟩
  exact ⟨y,hy,fun z hz => he.symm ▸ Nat.le_findGreatest (bd z hz) (show Q (f z) from ⟨z,hz,rfl⟩)⟩

theorem gap {f m n : ℕ} (hm : f ∣ m) (hn : f ∣ n) (hlt : m < n) : m + f ≤ n := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hn hm)
  omega

theorem dimMap {U : Type*} [AddCommGroup U] [Module K U] (A : Submodule K E)
    (g : E →ₗ[K] U) : finrank K (A.map g) + finrank K (A ⊓ ker g : Submodule K E) =
    finrank K A := by
  have h := (g.domRestrict A).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict] at h
  have he := (Submodule.comapSubtypeEquivOfLe (inf_le_left : A ⊓ ker g ≤ A)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at he
  rwa [he] at h

theorem mapSelf (X : Submodule K E) : X.map X.mkQ = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero X).mpr hx

theorem grow {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (X : Submodule K E) (A : Submodule K U) (g : U →ₗ[K] E) :
    finrank K (X ⊔ A.map g : Submodule K E) + finrank K (A ⊓ X.comap g : Submodule K U) =
      finrank K X + finrank K A := by
  have h := dimMap A (X.mkQ.comp g)
  have h' := dimMap (X ⊔ A.map g) X.mkQ
  rw [ker_comp, Submodule.ker_mkQ, Submodule.map_comp] at h
  rw [Submodule.ker_mkQ, inf_eq_right.mpr le_sup_left, Submodule.map_sup,
      mapSelf X, bot_sup_eq] at h'
  omega

theorem rankSup {U : Type*} [AddCommGroup U] [Module K U]
    (X : Submodule K E) (g : U →ₗ[K] E) :
    finrank K (X ⊔ range g : Submodule K E) =
      finrank K X + finrank K (range (X.mkQ.comp g)) := by
  have h := dimMap (X ⊔ range g) X.mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.mpr le_sup_left, Submodule.map_sup,
      mapSelf X, bot_sup_eq, ← range_comp] at h
  omega

end Wild
