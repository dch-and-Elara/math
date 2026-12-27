import Descent.GlobalSelmer
import Descent.GlobalCurve
import Tower.DetectArchive

namespace Seven.Descent.Global

open Seven.Tower.LocalGlobal Seven.Tower.Detection
noncomputable section

theorem local_norm_projection_injective {A B : Type*} [CommGroup A] [CommGroup B]
    (N : B →* A) : Function.Injective (fun w : {x : A × B // x.1 * N x.2 = 1} => w.val.2) := by
  intro u v h
  change u.val.2 = v.val.2 at h
  apply Subtype.ext
  refine Prod.ext ?_ h
  apply mul_right_cancel (b := N v.val.2)
  exact (show u.val.1 * N v.val.2 = 1 from h ▸ u.property).trans v.property.symm

/-- The local part of the multiplication-by-two cohomology sequence, with
the quartic projection of the explicit norm-kernel isomorphism. -/
structure KummerAt (a : Side) (p : ℕ) (G : Type*) [AddCommGroup G] where
  Points : Type
  H : Type
  [pointsGroup : AddCommGroup Points]
  [cohomGroup : AddCommGroup H]
  connecting : Points →+ H
  forget : H →+ G
  coordinate : H →+ Additive (Fibre a p)
  coordinate_injective : Function.Injective coordinate
  exactness : connecting.range = forget.ker
  dimension_equiv : connecting.range ≃ Fin (2^dimension a p)

attribute [instance] KummerAt.pointsGroup KummerAt.cohomGroup

namespace KummerAt

variable {a : Side} {p : ℕ} {G : Type*} [AddCommGroup G]
    (D : KummerAt a p G)

def image : Subgroup (Fibre a p) where
  carrier := {x | ∃ P, D.coordinate (D.connecting P) = Additive.ofMul x}
  one_mem' := ⟨0,by rw [map_zero,map_zero]; rfl⟩
  mul_mem' := by
    rintro x y ⟨P,hP⟩ ⟨Q,hQ⟩
    exact ⟨P+Q,by rw [map_add,map_add,hP,hQ]; rfl⟩
  inv_mem' := by
    rintro x ⟨P,hP⟩
    exact ⟨-P,by rw [map_neg,map_neg,hP]; rfl⟩

def imageEquiv : D.connecting.range ≃ D.image :=
  Equiv.ofBijective (fun h => ⟨Additive.toMul (D.coordinate h.val),by
    obtain ⟨P,hP⟩ := h.property
    exact ⟨P,congrArg D.coordinate hP⟩⟩) ⟨
    (fun _ _ he => Subtype.ext (D.coordinate_injective (congrArg
      (fun x : D.image => Additive.ofMul x.val) he))),
    (by
      rintro ⟨x,⟨P,hP⟩⟩
      exact ⟨⟨D.connecting P,⟨P,rfl⟩⟩,Subtype.ext hP⟩)⟩

theorem finite : Finite D.image :=
  Finite.of_injective _ (D.imageEquiv.symm.trans D.dimension_equiv).injective

theorem card : Nat.card D.image = 2^dimension a p := by
  rw [Nat.card_congr (D.imageEquiv.symm.trans D.dimension_equiv),Nat.card_fin]

theorem mem_iff (x : D.H) : Additive.toMul (D.coordinate x) ∈ D.image ↔ D.forget x = 0 := by
  change (∃ P, D.coordinate (D.connecting P) = D.coordinate x) ↔ x ∈ D.forget.ker
  rw [← D.exactness]
  exact exists_congr fun _ => D.coordinate_injective.eq_iff

end KummerAt

abbrev RecordedPlace := {v : PlaceQ // v.val = 0 ∨ v.val ∈ support}

section
variable {H G : Type} [AddCommGroup H] [AddCommGroup G] {L : PlaceQ → Type*}
    [∀ v, AddCommGroup (L v)] (loc : ∀ v, G →+ L v) (δ : H →+ G) (r : Run)

/-- External inputs are the local cohomology diagram, cardinality of the
point quotient and point evaluation formula of Stoll §4, together with
the good-prime result on the unramified kernel. -/
structure KummerDiagram where
  rootKernel : H ≃ RootKernel r.side
  atPlace : ∀ v : RecordedPlace, KummerAt r.side v.val.val (L v.val)
  restrict : ∀ v : RecordedPlace, H →+ (atPlace v).H
  natural : ∀ (v : RecordedPlace) (x : H), (atPlace v).forget (restrict v x) = loc v.val (δ x)
  squareclass : ∀ (v : RecordedPlace) (x : H), (atPlace v).coordinate (restrict v x) =
    Additive.ofMul (localize r.side v.val.val (rootKernel x).val.2)
  good : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ((monicQuintic r.side r.twist).map (Int.castRingHom (ZMod p))).Separable →
    ∀ x : H, loc ⟨p,.inr hp⟩ (δ x) = 0 ↔ Unramified p (rootKernel x).val.2
  evaluation : ∀ (v : RecordedPlace) (w : Witness),
    w.check r.side r.twist v.val.val = true →
    Witness.Point r.side r.twist v.val.val v.val.property w →
    Witness.avoidsZero w →
    w.squareclassRepresentative r.twist (theta r.side) ≠ 0 →
    ∃ P : (atPlace v).Points, (atPlace v).coordinate ((atPlace v).connecting P) =
      Additive.ofMul (localize r.side v.val.val (witnessClass r w))

variable {loc δ r}

private theorem admissible (p : ℕ) (h : p = 0 ∨ p ∈ support) : p = 0 ∨ p.Prime :=
  h.imp_right rational_prime

def KummerDiagram.kummer (D : KummerDiagram loc δ r) (p : ℕ) : Subgroup (Fibre r.side p) :=
  if h : p = 0 ∨ p ∈ support then (D.atPlace ⟨⟨p,admissible p h⟩,h⟩).image else ⊥

theorem KummerDiagram.kummer_eq (D : KummerDiagram loc δ r) (v : RecordedPlace) :
    D.kummer v.val.val = (D.atPlace v).image := by
  rcases v with ⟨⟨p,hp⟩,h⟩
  exact dite_eq_left h

def KummerDiagram.descent (D : KummerDiagram loc δ r) : DescentMaps loc δ r where
  rootKernel := D.rootKernel
  kummer := D.kummer
  finite v hv := (D.kummer_eq ⟨v,hv⟩).symm ▸ (D.atPlace ⟨v,hv⟩).finite
  bound v hv := by
    rw [D.kummer_eq ⟨v,hv⟩]
    exact (D.atPlace ⟨v,hv⟩).card.le
  compare v hv x := by
    let u : RecordedPlace := ⟨v,hv⟩
    have h := (D.atPlace u).mem_iff (D.restrict u x)
    rw [D.squareclass u x,D.natural u x] at h
    change loc v (δ x) = 0 ↔ localize r.side v.val (D.rootKernel x).val.2 ∈ D.kummer v.val
    rw [D.kummer_eq u]
    exact h.symm
  good p hp h x := by
    obtain ⟨h₂,hs⟩ := monic_good r.side r.twist hp h
    exact D.good p hp h₂ (by rwa [monic_quintic_map]) x
  point p hp hv w hc hw ha hn :=
    (D.kummer_eq ⟨⟨p,hp⟩,hv⟩).symm ▸ D.evaluation ⟨⟨p,hp⟩,hv⟩ w hc hw ha hn

theorem column_mem_of_diagram (hr : r ∈ Archive.allRuns) (D : KummerDiagram loc δ r)
    {t : K r.side} (ht : Column r t) :
    ∃ x : selmer loc δ, toClass D.descent x.val = cl t := by
  obtain ⟨b,hb,he⟩ := ht
  let x := (toClass D.descent).symm (globalBasis hr b).val
  have hx : toClass D.descent x = (globalBasis hr b).val := Equiv.apply_symm_apply _ _
  have hm : x ∈ selmer loc δ := by
    rw [all_local hr D.descent x,hx]
    exact ⟨(globalBasis hr b).property,(matrix_test hr D.descent b).mp hb⟩
  exact ⟨⟨x,hm⟩,hx.trans ((basis_pick hr b).trans he)⟩

theorem column_mem_of_localData (hr : r ∈ Archive.allRuns) (D : LocalData loc δ r)
    {t : K r.side} (ht : Column r t) :
    ∃ x : selmer loc δ, coordinate D x.val = cl t := by
  obtain ⟨b,hb,he⟩ := ht
  let x := (coordinate D).symm (globalBasis hr b).val
  have hx : coordinate D x = (globalBasis hr b).val := Equiv.apply_symm_apply _ _
  refine ⟨⟨x,?_⟩,hx.trans ((basis_pick hr b).trans he)⟩
  apply local_to_selmer hr D x
  · rw [hx]; exact (globalBasis hr b).property
  rw [hx]
  rw [evalColumns_ofFn,Run.zero_iff_rows (List.all_eq_true.mp Archive.allRuns_checked r hr)] at hb
  intro row hw
  rw [basis_pick]
  obtain ⟨d⟩ := archived_rows hr row hw
  exact span_mem hr D hw d _ (hb row hw)

end

#print axioms column_mem_of_localData
#print axioms column_mem_of_diagram
#print axioms KummerDiagram.descent

end
end Seven.Descent.Global
