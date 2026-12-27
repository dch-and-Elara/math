import Tower.EtaleDiagram
import Tower.PacketLocal
import Tower.UniformOldPacket
import Tower.UniformSquareChart

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Ambient Seven.Tower.RationalSites
noncomputable section

def lateRecorded : RecordedPlace := ⟨⟨latePrime,.inr (by norm_num)⟩,.inr (by decide)⟩

lemma late_fibre_finite (a : Side) : Finite (Fibre a latePrime) := by
  let v := latePlace a
  have odd : (2 : O a) ∉ ideal v.g := by simpa using late_unit a (m := 2) (by decide)
  let e := completionCoordinates v odd (completionGenerator v)
  apply Finite.of_injective (fun x : Fibre a latePrime => e (x (lateAbove a)))
  intro x y h
  funext w
  have ew : w = lateAbove a := Subsingleton.elim _ _
  subst w
  exact e.injective h

lemma branch_coordinate (a : Side) (d : ℤ) :
    generalBranch a d = cl (-(d : K a)*theta a) := by
  change cl (algebraMap (O a) (K a) (-(d:O a)*thetaInt a)) = _
  rw [map_mul,map_neg,map_intCast]
  exact congrArg cl (congrArg (-(d:K a) * ·) (thetaInt_val a))

section RecordedFresh
variable {a : Side} {C : Norm.Coeff rational} {h : Compatible C} {d : ℤ}
  (E : Etale h a d) {p : ℕ} (hp : p.Prime) (mem : p ∈ support)
  {M : Type} [CommGroup M] (coords : Fibre a p ≃* M)

/-- Use the same local cohomology image in the archive and the batch,
with the additional change of completed squareclass coordinates. -/
def recordedFresh : Fresh E p M where
  prime := hp
  e := (E.ev ⟨⟨p,.inr hp⟩,.inr mem⟩).trans coords.toAdditive
  restrict := coords.toMonoidHom.comp (localize a p)
  natural x := congrArg coords.toAdditive (E.natural ⟨⟨p,.inr hp⟩,.inr mem⟩ x)

theorem recordedFresh_image :
    (recordedFresh E hp mem coords).image = (E.oldImage p).map coords.toMonoidHom := by
  let v : RecordedPlace := ⟨⟨p,.inr hp⟩,.inr mem⟩
  have he : E.oldImage p = (localChart v (E.ev v) (E.size v)).image :=
    dite_eq_left (Or.inr mem)
  rw [he]
  ext x
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨(E.ev v (connectLocal C (place v.val) P)).toMul,⟨P,rfl⟩,?_⟩
    exact congrArg Additive.toMul hP
  · rintro ⟨y,⟨P,hP⟩,e⟩
    exact ⟨P,(congrArg coords.toAdditive hP).trans (congrArg Additive.ofMul e)⟩

end RecordedFresh

section EtaleImage
variable {a : Side} {C : ℤ → Norm.Coeff rational} {h : ∀ d, Compatible (C d)}
  (A : ∀ d, d ≠ 0 → Etale (h d) a d)

def etaleOldImage (d : ℤ) (l : ℕ) : Subgroup (Fibre a l) :=
  if nd : d ≠ 0 then
    if hl : l = 0 ∨ l ∈ support then
      let v : RecordedPlace := ⟨⟨l,hl.imp_right rational_prime⟩,hl⟩
      (localChart v ((A d nd).ev v) ((A d nd).size v)).image
    else ⊥
  else ⊥

theorem etaleOldImage_at (d : ℤ) (nd : d ≠ 0) (v : RecordedPlace) :
    etaleOldImage A d v.val.val = (localChart v ((A d nd).ev v) ((A d nd).size v)).image := by
  rcases v with ⟨⟨p,hp⟩,hl⟩
  exact (dite_eq_left nd).trans (dite_eq_left hl)

theorem etaleOldImage_eq (d : ℤ) (nd : d ≠ 0) : etaleOldImage A d = (A d nd).oldImage := by
  funext l
  exact dite_eq_left nd

theorem etaleOldImage_in_diagram (r : Run) (hs : r.side = a) (nd : r.twist ≠ 0) (v : RecordedPlace) :
    etaleOldImage A r.twist v.val.val =
      (hs ▸ ((hs.symm ▸ A r.twist nd : Etale (h r.twist) r.side r.twist).diagram r nd).kummer v.val.val) := by
  subst a
  rw [etaleOldImage_at A _ nd v]
  exact (((A r.twist nd).diagram r nd).kummer_eq v).symm

/-- Closed-point descriptions of the actual old images. The only extra
geometric input here is the description of these images by closed-point
norms (Stoll, §4), before comparing any two twists. -/
def OldEvaluation.ofEtale {R : Type} {P : SquarePlace → Type}
    (real : ClosedPointEvaluation ℝ (Fibre a 0) R)
    (finite : ∀ l : SquarePlace, ClosedPointEvaluation ℚ_[l.val] (Fibre a l.val) (P l))
    (real_value : ∀ d, d ≠ 0 → etaleOldImage A d 0 = real.kummer (d:ℝ))
    (finite_value : ∀ (l : SquarePlace) (d : ℤ), d ≠ 0 →
      etaleOldImage A d l.val = (finite l).kummer (d:ℚ_[l.val])) : OldEvaluation a :=
  ⟨R,real,P,finite,etaleOldImage A,real_value,finite_value⟩

end EtaleImage

/-- The late component comes directly from the recorded Kummer diagram.
The supplied equality identifies the two representations of its point
image, at this single place, before any change of twist. -/
theorem LateKummer.ofEtale {a : Side} (E : OldEvaluation a)
    {C : ℤ → Norm.Coeff rational} {h : ∀ d, Compatible (C d)}
    (A : ∀ d, d ≠ 0 → Etale (h d) a d)
    (value : ∀ d (nd : d ≠ 0), E.image d latePrime =
      (localChart lateRecorded ((A d nd).ev lateRecorded) ((A d nd).size lateRecorded)).image) :
    LateKummer a E where
  finite d := by
    let _ := late_fibre_finite a
    infer_instance
  bound d nd := by
    have card := (localChart lateRecorded ((A d nd).ev lateRecorded) ((A d nd).size lateRecorded)).card
    have dim : dimension a latePrime = 1 := by cases a <;> decide +kernel
    have eq : Nat.card (E.image d latePrime) = 2^dimension a latePrime :=
      (congrArg (fun U : Subgroup (Fibre a latePrime) => Nat.card U) (value d nd)).trans card
    rw [eq,dim]
    decide
  branch d nd := by
    rw [value d nd,branch_coordinate]
    exact (A d nd).branchAt lateRecorded

theorem OldEvaluation.late_ofEtale {a : Side} (E : OldEvaluation a)
    {C : ℤ → Norm.Coeff rational} {h : ∀ d, Compatible (C d)}
    (A : ∀ d, d ≠ 0 → Etale (h d) a d) (image : E.image = etaleOldImage A) :
    LateKummer a E := by
  apply LateKummer.ofEtale E A
  intro d nd
  rw [image]
  exact etaleOldImage_at A d nd lateRecorded

#print axioms LateKummer.ofEtale
#print axioms etaleOldImage_in_diagram
#print axioms OldEvaluation.late_ofEtale
#print axioms recordedFresh_image
end
end Seven.Tower.Uniform
