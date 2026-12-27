import Tower.FixedHilbert
import Tower.UniformCharacters
import Tower.UniformCounts

namespace Seven.Tower.FixedField

open NumberField Seven.Descent Seven.Descent.FirstPair
open Seven.Tower.SignAction Seven.Tower.Primes.Data
noncomputable section

/-- The fixed field together with the data consumed by the prime family.
Root containment is uniform over sublists of the largest old support. -/
structure Built where
  field : FieldInClosure
  [finite : FiniteDimensional ℚ field]
  [galois : IsGalois ℚ field]
  inputs : FieldInputs field
  cyclotomic : cyclotomicRoot ∈ field
  rayField : NarrowRayField inputs.incl modulus
  ray_inside : rayField.field ≤ field
  generator_roots : ∀ {ps : List ℕ}, ps ⊆ oldSupport →
    ∀ x ∈ Global.generators .B ps, ∃ r : IntClosure, r.val ∈ field ∧ r^2 = value inputs.incl x
  supported_roots : ∀ {ps : List ℕ}, Global.Valid ps → ps ⊆ oldSupport →
    ∀ x : Global.O .B, Global.Supported ps (Global.image (a := .B) x) →
      ∃ r : IntClosure, r.val ∈ field ∧ r^2 = value inputs.incl x

attribute [instance] Built.finite Built.galois

def build (ram : RamificationRules) (ray : NarrowRayExistence) (hilbert : HilbertSymbols) :
    Built := by
  let R : NarrowRayField incl modulus :=
    Classical.choice (ray K incl modulus modulus_pos (dvd_trans (by decide : 2 ∣ 8) eight_dvd_modulus))
  let E := normalField incl R.field
  have roots {x : 𝓞 K} (hx : x ∈ fixedRadicands) :
      (sqrtOf incl x).val ∈ E :=
    radicals_le_normal incl R.field (sqrt_mem_radicals incl hx)
  let input : FieldInputs E := {
    incl := incl
    inside := incl_mem_normal incl R.field
    cyclo := ⟨root19,root19_primitive,cyclo_le_normal incl R.field root19_mem⟩
    r33 := ⟨sqrtOf incl 33,roots (by simp [fixedRadicands]),
      (sqrtOf_sq incl 33).trans (Subtype.ext (map_ofNat incl 33))⟩
    thetaRoot := ⟨sqrtOf incl theta,roots (.tail _ (.head _)),sqrtOf_sq incl theta⟩
    places := hilbert.places
    unramified := by
      intro p hp hn P hP hov
      apply normal_unramified ram incl R.field R.unramified hp hn _
        (Ideal.comap_isPrime _ _)
      rw [Ideal.mem_comap,map_natCast]
      exact hov
    ray := normal_rayLaw incl R hilbert.charts
    symbols := hilbert.productLaw }
  exact {
    field := E
    inputs := input
    cyclotomic := cyclo_le_normal incl R.field (mem_single cyclotomicRoot)
    rayField := R
    ray_inside := ray_le_normal incl R.field
    generator_roots := old_generator_roots incl R.field
    supported_roots := old_squareclass_roots incl R.field }

theorem exists_inputs (ram : RamificationRules) (ray : NarrowRayExistence) (hilbert : HilbertSymbols) :
    Nonempty Built := ⟨build ram ray hilbert⟩

theorem exists_fieldInputs (ram : RamificationRules) (ray : NarrowRayExistence) (hilbert : HilbertSymbols) :
    ∃ (N : FieldInClosure) (f : FiniteDimensional ℚ N) (g : IsGalois ℚ N),
      Nonempty (@FieldInputs N f g) := by
  let B := build ram ray hilbert
  exact ⟨B.field,B.finite,B.galois,⟨B.inputs⟩⟩

def Built.family (B : Built) (ch : Chebotarev) : Seven.Tower.Uniform.PrimeFamily B.inputs :=
  Seven.Tower.Uniform.chooseFamily B.inputs ch

theorem Built.class_root (B : Built) {ps : List ℕ} (hs : Global.Valid ps) (hp : ps ⊆ oldSupport)
    {c : Global.Sq (Global.K .B)} (hc : Global.Supported ps c) :
    ∃ x : Global.O .B, x ≠ 0 ∧ Global.image x = c ∧
      ∃ r : IntClosure, r.val ∈ B.field ∧ r^2 = value B.inputs.incl x := by
  obtain ⟨x,hx,he⟩ := Global.integral_representative (a := .B) c
  exact ⟨x,hx,he,B.supported_roots hs hp x (he.symm ▸ hc)⟩

theorem old_support_bound {ps : List ℕ} (h : ps ⊆ oldSupport) :
    ∀ p ∈ ps, p < 797 ∨ p = 85121 := by
  intro p hp
  have hm := h hp
  simp only [oldSupport,List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

theorem uniform_old_subset (u v : Bool) : Seven.Tower.Uniform.oldPlaces u v ⊆ oldSupport := by
  intro p hp
  cases u <;> cases v <;>
    simp [Seven.Tower.Uniform.oldPlaces,oldSupport] at hp ⊢ <;> omega

theorem Built.uniform_roots (B : Built) (u v : Bool) :
    ∀ x ∈ Global.generators .B (Seven.Tower.Uniform.oldPlaces u v),
      ∃ r : IntClosure, r.val ∈ B.field ∧ r^2 = value B.inputs.incl x :=
  B.generator_roots (uniform_old_subset u v)

#print axioms exists_inputs
#print axioms exists_fieldInputs
#print axioms Built.family
#print axioms Built.uniform_roots
#print axioms old_squareclass_roots

end
end Seven.Tower.FixedField
