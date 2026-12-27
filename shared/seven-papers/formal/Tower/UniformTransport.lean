import Tower.UniformCounts

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global
noncomputable section

/-! The odd-degree descent evaluation on a divisor of closed points is
the product of their norms. Under the isomorphism of square twists in
the unscaled model, each abscissa and each residue field is unchanged.
In the monic model a point of degree e contributes a factor d^e.
Stoll, Implementing 2-descent, §4, Lemmas 4.1 and 4.3. -/

variable {F M X : Type*} [Field F] [CommGroup M]

structure ClosedPointEvaluation (F M X : Type*) [Field F] [CommGroup M] where
  field : X → Type*
  [fieldInst : ∀ x, Field (field x)]
  base : ∀ x, F →+* field x
  abscissa : ∀ x, field x
  quartic : ∀ x, field x → field x
  admissible : X → Prop
  degree : X → ℕ
  normValue : X → M
  rational : Sq F →* M

attribute [instance] ClosedPointEvaluation.fieldInst

namespace ClosedPointEvaluation
variable (E : ClosedPointEvaluation F M X)

def occurs (d : F) (x : X) : Prop :=
  E.admissible x ∧ ∃ y : E.field x, y ≠ 0 ∧
    y^2 = E.base x d * E.abscissa x * E.quartic x (E.abscissa x)

def value (d : F) (x : X) : M := E.rational (cl d)^E.degree x * E.normValue x

def kummer (d : F) : Subgroup M :=
  Subgroup.closure {z | ∃ x, E.occurs d x ∧ E.value d x = z}

lemma occurs_rescale {d e t : F} (nt : t ≠ 0) (he : e = d*t^2) (x : X) :
    E.occurs d x ↔ E.occurs e x := by
  have hnt : E.base x t ≠ 0 := (map_ne_zero_iff _ (E.base x).injective).mpr nt
  have he' : E.base x e = E.base x d*(E.base x t)^2 := by rw [he,map_mul,map_pow]
  constructor
  · rintro ⟨h,y,ny,hy⟩
    refine ⟨h,y*E.base x t,mul_ne_zero ny hnt,?_⟩
    rw [mul_pow,hy,he']
    ring
  · rintro ⟨h,y,ny,hy⟩
    refine ⟨h,y/E.base x t,div_ne_zero ny hnt,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 2 hnt),hy,he']
    ring

theorem kummer_rescale {d e t : F} (nd : d ≠ 0) (nt : t ≠ 0) (he : e = d*t^2) :
    E.kummer e = E.kummer d := by
  have cls : cl e = cl d := by
    have ht : cl (t^2) = 1 := (cl_eq _).mpr ⟨t,sq _⟩
    rw [he,cl_mul nd (pow_ne_zero 2 nt),ht,mul_one]
  unfold kummer
  congr 1
  ext z
  exact exists_congr fun x => and_congr (E.occurs_rescale nt he x).symm
    (by simp only [value,cls])

end ClosedPointEvaluation

/-! At 85121 the quartic fibre is inert and the local image has
dimension one. A nonsquare branch representative exhausts that line. -/

lemma line_eq {U V : Subgroup M} (w : M) (h₁ : w ≠ 1)
    (Ucard : Nat.card U ≤ 2) (Vcard : Nat.card V ≤ 2)
    [Finite U] [Finite V] (hU : w ∈ U) (hV : w ∈ V) :
    U = V := by
  have span (A : Subgroup M) [Finite A] (card : Nat.card A ≤ 2) (mem : w ∈ A) :
      ∀ x : M, x ∈ A ↔ x = 1 ∨ x = w := by
    let f (b : Bool) : A := if b then ⟨w,mem⟩ else 1
    have inj : Function.Injective f := by
      intro a b e
      have h := congrArg (fun x : A => x.val) e
      cases a <;> cases b
      · rfl
      · exact (h₁ h.symm).elim
      · exact (h₁ h).elim
      · rfl
    have eq : Nat.card Bool = Nat.card A :=
      le_antisymm (Nat.card_le_card_of_injective f inj) (by simpa [Nat.card_eq_fintype_card] using card)
    have onto := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2
    intro x
    constructor
    · intro h
      obtain ⟨b,hb⟩ := onto ⟨x,h⟩
      have eq := (congrArg Subtype.val hb).symm
      cases b
      · exact .inl eq
      · exact .inr eq
    · rintro (rfl|rfl)
      · exact A.one_mem
      · exact mem
  ext x
  rw [span U Ucard hU,span V Vcard hV]

theorem inert_old_transport {K : Type*} [Field K] (φ : K →+* K) {w t : K}
    (U V : Subgroup (Sq K)) [Finite U] [Finite V]
    (u : Nat.card U ≤ 2) (v : Nat.card V ≤ 2) (hw : ¬ IsSquare w)
    (tw : IsSquare (φ t)) (nz : t ≠ 0) (nw : w ≠ 0)
    (old : cl w ∈ V) (new : cl (φ t*w) ∈ U) : U = V := by
  have e : cl (φ t*w) = cl w := by
    rw [cl_mul ((map_ne_zero_iff _ φ.injective).mpr nz) nw,(cl_eq _).mpr tw,one_mul]
  rw [e] at new
  exact line_eq _ (mt (cl_eq _).mp hw) u v new old

#print axioms ClosedPointEvaluation.kummer_rescale
#print axioms inert_old_transport
end
end Seven.Tower.Uniform
