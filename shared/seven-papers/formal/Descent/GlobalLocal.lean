import Descent.GlobalCompletion
import Descent.Main

namespace Seven.Descent.Global

open NumberField Archive Seven.Mumford
noncomputable section

section Squares
variable {E F : Type*} [Field E] [Field F]

theorem quotient_sq_surjective (L : Type*) [Field L] : Function.Surjective (quotient L) :=
  QuotientGroup.mk'_surjective (powMonoidHom (α := Lˣ) 2).range

def sqMap (φ : E →+* F) : Sq E →* Sq F :=
  QuotientGroup.lift (powMonoidHom (α := Eˣ) 2).range
    ((quotient F).comp (Units.map φ.toMonoidHom)) (by
      rintro _ ⟨v,rfl⟩
      rw [MonoidHom.mem_ker]
      rw [show (powMonoidHom (α := Eˣ) 2) v = v^2 from rfl]
      rw [map_pow,sq,sq_id])

theorem sqMap_cl (φ : E →+* F) (x : E) : sqMap φ (cl x) = cl (φ x) := by
  by_cases hx : x = 0
  · simp [hx,cl]
  let u := Units.mk0 x hx
  change sqMap φ (cl u.val) = cl (Units.map φ.toMonoidHom u).val
  rw [cl_unit,cl_unit]
  rfl

end Squares

variable {a : Side}

abbrev Above (a : Side) (p : ℕ) := {v : Place a // v.g ∈ above a p}

def Fibre (a : Side) : ℕ → Type
  | 0 => (K a →+* ℝ) → Sq ℝ
  | p+1 => (v : Above a (p+1)) → Sq v.val.L

instance (a : Side) (p : ℕ) : CommGroup (Fibre a p) := by
  cases p <;> simp only [Fibre] <;> infer_instance

def localize (a : Side) : (p : ℕ) → Sq (K a) →* Fibre a p
  | 0 => MonoidHom.pi fun φ : K a →+* ℝ => sqMap φ
  | p+1 => MonoidHom.pi fun v : Above a (p+1) => sqMap v.val.embed

theorem localize_finite {p : ℕ} (x : K a) (v : Above a (p+1)) :
    (show (w : Above a (p+1)) → Sq w.val.L from localize a (p+1) (cl x)) v =
      cl (v.val.embed x) := sqMap_cl _ _

theorem finite_square {p : ℕ} (x : O a) :
    localize a (p+1) (image x) = 1 ↔
    ∀ v : Above a (p+1), LocalSquare (ideal v.val.g) x := by
  change (fun v : Above a (p+1) => sqMap v.val.embed (cl (x : K a))) = (fun _ => 1) ↔ _
  rw [funext_iff]
  exact forall_congr' fun v => by rw [sqMap_cl,cl_eq,Place.square_int]

theorem localize_real (x : K a) :
    localize a 0 (cl x) = 1 ↔ ∀ φ : K a →+* ℝ, 0 ≤ φ x := by
  change (fun φ : K a →+* ℝ => sqMap φ (cl x)) = (fun _ => 1) ↔ _
  rw [funext_iff]
  exact forall_congr' fun φ => by rw [sqMap_cl,cl_eq,Real.isSquare_iff]

theorem places_complete {p : ℕ} (hp : p ∈ support) (I : Ideal (O a)) :
    I.IsPrime ∧ (p : O a) ∈ I ↔ ∃ v : Above a p, I = ideal v.val.g := by
  rw [above_iff hp]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨⟨⟨x,((packets a hp).all x hx).1⟩,hx⟩,he⟩
  · rintro ⟨v,he⟩
    exact ⟨_,v.property,he⟩

def theta (a : Side) := QPoly.eval (root a) a.theta

def witnessClass (r : Run) (w : Witness) :=
  cl (w.squareclassRepresentative r.twist (theta r.side))

def imageOf (r : Run) (row : LocalRow) :=
  row.witnesses.map (fun w => localize r.side row.place (witnessClass r w))

def columnsAt (r : Run) (row : LocalRow) :=
  (classes r).map (localize r.side row.place)

theorem witness_coeffs (r : Run) (row : LocalRow) :
    imageOf r row = (row.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta)).map
      (fun u => localize r.side row.place (cl (QPoly.eval (root r.side) u))) := by
  simp only [imageOf,witnessClass,theta,List.map_map,Function.comp_def,Witness.eval_representativeCoeffs]

theorem columns_coeffs (r : Run) (row : LocalRow) :
    columnsAt r row = r.generators.map
      (fun u => localize r.side row.place (cl (QPoly.eval (root r.side) u))) := by
  simp only [columnsAt,classes,input,List.map_map,Function.comp_def]

theorem witness_nonzero_all :
    allRuns.all (fun r => r.localRows.all fun row => row.witnesses.all fun w =>
      decide (w.squareclassRepresentative r.twist (theta r.side) ≠ 0)) = true := by
  set_option maxHeartbeats 4000000 in
    decide +kernel

theorem witness_nonzero {r : Run} (hr : r ∈ allRuns) {row : LocalRow}
    (hrow : row ∈ r.localRows) {w : Witness} (hw : w ∈ row.witnesses) :
    w.squareclassRepresentative r.twist (theta r.side) ≠ 0 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp witness_nonzero_all r hr) row hrow) w hw)

end
end Seven.Descent.Global
