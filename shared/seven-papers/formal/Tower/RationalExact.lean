import Tower.NormRational
import Descent.GlobalSelmer

namespace Seven.Tower
open LocalGlobal Seven.Descent Seven.Descent.Global
noncomputable section

/-- Global Kummer sequence before any of the local equations are imposed. -/
structure RationalExact (A : Type) [AddCommGroup A] (r : ℕ) where
  M : Type
  H : Type
  T : Type
  G : Type
  L : PlaceQ → Type
  [am : AddCommGroup M]
  [ah : AddCommGroup H]
  [at' : AddCommGroup T]
  [ag : AddCommGroup G]
  [al : ∀ v, AddCommGroup (L v)]
  [ft : Finite T]
  e : M ≃+ (Fin r → ℤ) × T
  tors : Nat.card (Two T) = 2
  i : M →+ H
  δ : H →+ G
  loc : ∀ v, G →+ L v
  pt : i.ker = (nsmulAddMonoidHom (α:=M) 2).range
  ex : i.range = δ.ker
  range2 : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0
  identify : primary loc ≃+ A

attribute [instance] RationalExact.am RationalExact.ah RationalExact.at'
  RationalExact.ag RationalExact.al RationalExact.ft

namespace RationalExact
variable {A : Type} [AddCommGroup A] {r : ℕ} (E : RationalExact A r)
abbrev Sel := ↥(selmer E.loc E.δ)

def proj : E.Sel →+ twoSubgroup A where
  toFun x := ⟨E.identify (restrict E.loc E.δ E.range2 x).val,by
    change (2:ℕ) • E.identify (restrict E.loc E.δ E.range2 x).val = 0
    rw [← map_nsmul,(restrict E.loc E.δ E.range2 x).property,map_zero]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' := by intros; apply Subtype.ext; simp

lemma surj : Function.Surjective E.proj := by
  rintro ⟨a,ha⟩
  have ht : (2:ℕ) • E.identify.symm a = 0 := by
    rw [← map_nsmul,show (2:ℕ) • a = 0 from ha,map_zero]
  obtain ⟨x,hx⟩ := onto E.loc E.δ E.range2 ⟨_,ht⟩
  exact ⟨x,Subtype.ext (by change E.identify (restrict E.loc E.δ E.range2 x).val = a
                           rw [hx]; exact E.identify.apply_symm_apply _)⟩

lemma kernel : E.proj.ker = (includeKernel E.loc E.δ).range := by
  rw [exact_kernel E.loc E.δ E.range2]
  ext x
  simp only [AddMonoidHom.mem_ker]
  constructor
  · intro he
    apply Subtype.ext
    apply E.identify.injective
    rw [ZeroMemClass.coe_zero,map_zero]
    exact congrArg Subtype.val he
  · intro he
    apply Subtype.ext
    change E.identify (restrict E.loc E.δ E.range2 x).val = 0
    rw [he,ZeroMemClass.coe_zero,map_zero]

lemma card : Nat.card E.Sel = 2^(r+1) * Nat.card (Two A) := by
  let f := includeKernel E.loc E.δ
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun v : E.Sel => v.val) h)
  let e : E.δ.ker ≃ f.range := Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  have hk : Nat.card E.proj.ker = 2^(r+1) := by
    rw [E.kernel,← Nat.card_congr e,← E.ex,← AddSubgroup.index_ker,E.pt]
    exact point_index r E.e E.tors
  rw [E.proj.ker.card_eq_card_quotient_mul_card_addSubgroup,hk,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective E.proj E.surj).toEquiv,mul_comm]
  rfl

theorem finite (h : Nat.card E.Sel ≠ 0) : Finite (Two A) :=
  Nat.finite_of_card_ne_zero fun he => h (by rw [E.card,he,mul_zero])

theorem count [Fintype (Two A)] {B : Type} (e : E.Sel ≃ B) :
    KummerCount A r (Nat.card B) := by
  rw [KummerCount,← Nat.card_congr e,E.card,Nat.card_eq_fintype_card]

theorem archive (u : Run) (hu : u ∈ Archive.allRuns) (D : DescentMaps E.loc E.δ u) :
    ∃ _ : Fintype (Two A), KummerCount A r (Matrix.ways u.columns 0) := by
  have h : Nat.card E.Sel = 2^u.nullity := selmer_card hu D
  let _ := E.finite (h.trans_ne (by positivity))
  let _ := Fintype.ofFinite (Two A)
  refine ⟨inferInstance,?_⟩
  have ha := E.count (selmerEquiv hu D)
  rwa [Nat.card_eq_fintype_card,card_solutions] at ha

end RationalExact
end
#print axioms RationalExact.card
#print axioms RationalExact.archive
end Seven.Tower
