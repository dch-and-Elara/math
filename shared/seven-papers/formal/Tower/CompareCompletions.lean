import Tower.CompareTransport

namespace Seven.Tower.Compare
open NumberField Seven.Tower.Primes.Data Seven.Tower.Jacobian Seven.Tower.RationalSites
noncomputable section

/-- A field-level completion chart. The correction fixes the upper global
field and accounts for the independent choices of closure embeddings. -/
structure FieldMatch (E : IntermediateField ℚ L) {F F' : Type} [Field F] [Field F']
    (i : L →+* AlgebraicClosure F) (j : L →+* AlgebraicClosure F')
    (r : Gal(AlgebraicClosure F/F) → Absolute) (a : Absolute) where
  adjust : E.fixingSubgroup
  iso : AlgebraicClosure F' ≃+* AlgebraicClosure F
  aut : Gal(AlgebraicClosure F'/F') ≃
    {g : Gal(AlgebraicClosure F/F) // r g ∈ E.fixingSubgroup}
  global_eq : ∀ x, iso (j x) = i (a⁻¹ (adjust.val x))
  aut_eq : ∀ (g : Gal(AlgebraicClosure F'/F')) x, iso (g x) = (aut g).val (iso x)

namespace FieldMatch

variable {E : IntermediateField ℚ L} {F F' : Type} [Field F] [Field F']
    {i : L →+* AlgebraicClosure F} {j : L →+* AlgebraicClosure F'}
    {r : Gal(AlgebraicClosure F/F) → Absolute} {a : Absolute}
    (m : FieldMatch E i j r a)

def changeLift (a' : Absolute) (h : a' * a⁻¹ ∈ E.fixingSubgroup) : FieldMatch E i j r a' where
  adjust := ⟨(a' * a⁻¹) * m.adjust.val,E.fixingSubgroup.mul_mem h m.adjust.property⟩
  iso := m.iso
  aut := m.aut
  global_eq x := by
    rw [m.global_eq]
    have he : a⁻¹*m.adjust.val = a'⁻¹*(a'*a⁻¹*m.adjust.val) := by group
    exact congrArg (fun f : Absolute => i (f x)) he
  aut_eq := m.aut_eq

theorem restriction (r' : Gal(AlgebraicClosure F'/F') → Absolute)
    (c : ∀ g x, i (r g x) = g (i x)) (c' : ∀ g x, j (r' g x) = g (j x)) (g) :
    a * r (m.aut g).val * a⁻¹ = m.adjust.val * r' g * m.adjust.val⁻¹ := by
  have e : a⁻¹*m.adjust.val*r' g = r (m.aut g).val*(a⁻¹*m.adjust.val) := by
    ext x
    apply i.injective
    change i (a⁻¹ (m.adjust.val (r' g x))) =
      i (r (m.aut g).val (a⁻¹ (m.adjust.val x)))
    rw [← m.global_eq, c',m.aut_eq,m.global_eq,c]
  calc
    _ = a*(r (m.aut g).val*(a⁻¹*m.adjust.val))*m.adjust.val⁻¹ := by group
    _ = _ := by rw [← e]; group

end FieldMatch

abbrev PlacesOf (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

/-- A choice of models for the actual completions. Isomorphisms over the
number field certify the models and keep their field structures explicit. -/
structure CompletionFamily (K : Type) [Field K] [NumberField K] where
  F : PlacesOf K → Type
  [field : ∀ v, Field (F v)]
  [algebra : ∀ v, Algebra K (F v)]
  infiniteIso : ∀ v : InfinitePlace K, Nonempty (F (.inl v) ≃ₐ[K] v.Completion)
  finiteIso : ∀ v : FinitePlace K,
    Nonempty (F (.inr v) ≃ₐ[K] v.maximalIdeal.adicCompletion K)

attribute [instance] CompletionFamily.field CompletionFamily.algebra

abbrev AtIncl (E : IntermediateField ℚ L) [NumberField E] (B : CompletionFamily E) :=
  ∀ w : PlacesOf E, L →+* AlgebraicClosure (B.F w)

def Extends (E : IntermediateField ℚ L) [NumberField E] (B : CompletionFamily E)
    (j : AtIncl E B) : Prop :=
  ∀ w (x : E), j w x.val = algebraMap E (AlgebraicClosure (B.F w)) x

/-- Completion/embedding correspondence over the rational field:
the local tests are indexed by embeddings of the upper number field,
and repetition of an upper place is allowed. -/
def RationalCompletions : Prop :=
  ∀ (E : IntermediateField ℚ L) [NumberField E] [IsGalois ℚ E]
    (B : CompletionFamily E) (j : AtIncl E B), Extends E B j →
    (∀ (v : Place) (a : Absolute), ∃ w : PlacesOf E,
      Nonempty (FieldMatch E (incl v).toRingHom (j w) (fun g => rational.res v g) a)) ∧
    (∀ w : PlacesOf E, ∃ (v : Place) (a : Absolute),
      Nonempty (FieldMatch E (incl v).toRingHom (j w) (fun g => rational.res v g) a))

/-- The same completion theorem for a finite normal extension of number
fields in the common closure. The structural maps are field maps only. -/
def RelativeCompletions : Prop :=
  ∀ (K E : IntermediateField ℚ L) [NumberField K] [NumberField E]
    [IsGalois ℚ K] [IsGalois ℚ E], K ≤ E →
    ∀ (A : CompletionFamily K) (B : CompletionFamily E)
      (i : AtIncl K A) (j : AtIncl E B), Extends K A i → Extends E B j →
    ∀ (r : ∀ v, Gal(AlgebraicClosure (A.F v)/A.F v) → K.fixingSubgroup),
    (∀ v g x, i v ((r v g).val x) = g (i v x)) →
    (∀ (v : PlacesOf K) (a : K.fixingSubgroup), ∃ w : PlacesOf E,
      Nonempty (FieldMatch E (i v) (j w) (fun g => (r v g).val) a.val)) ∧
    (∀ w : PlacesOf E, ∃ (v : PlacesOf K) (a : K.fixingSubgroup),
      Nonempty (FieldMatch E (i v) (j w) (fun g => (r v g).val) a.val))

end
end Seven.Tower.Compare
