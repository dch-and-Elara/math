import Descent.Archive
import Descent.Intervals
import Descent.Projection
import Mumford.Curve
import Mathlib.Topology.Order.IntermediateValue

namespace Seven.Descent

open Seven.Mumford (QPoly)

def Side.rootPolynomial : Side → QPoly
  | .J => Seven.Mumford.E
  | .B => Seven.Mumford.F

def Side.theta : Side → QPoly
  | .J => Seven.Mumford.thetaE
  | .B => Seven.Mumford.thetaF

def Side.boxes : Side → List Bounds
  | .J => [⟨-1495508/1000000,-1495507/1000000⟩, ⟨-219687/1000000,-219686/1000000⟩,
      ⟨1219686/1000000,1219687/1000000⟩, ⟨2495507/1000000,2495508/1000000⟩]
  | .B => [⟨-345046/1000000,-345045/1000000⟩, ⟨1345045/1000000,1345046/1000000⟩]

def bracket (p : QPoly) (I : Bounds) : Bool :=
  decide (I.lo ≤ I.hi ∧ QPoly.eval I.lo p * QPoly.eval I.hi p < 0)

theorem root_brackets (side : Side) :
    side.boxes.all (bracket side.rootPolynomial) = true := by
  cases side <;> decide +kernel

theorem eval_real_continuous (p : QPoly) : Continuous (fun x : ℝ => QPoly.eval x p) := by
  induction p with
  | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons a p ih =>
    simp only [QPoly.eval]
    exact continuous_const.add (continuous_id.mul ih)

theorem eval_cast (a : ℚ) (p : QPoly) :
    QPoly.eval (a : ℝ) p = ((QPoly.eval a p : ℚ) : ℝ) := by
  induction p with
  | nil => simp
  | cons q p ih => simp [QPoly.eval, ih]

theorem bracket_sound (p : QPoly) (I : Bounds) (h : bracket p I = true) :
    ∃ z : ℝ, I.Contains z ∧ QPoly.eval z p = 0 := by
  obtain ⟨hle,hprod⟩ : I.lo ≤ I.hi ∧ QPoly.eval I.lo p * QPoly.eval I.hi p < 0 :=
    of_decide_eq_true h
  have hab : (I.lo : ℝ) ≤ I.hi := by exact_mod_cast hle
  have hs : QPoly.eval (I.lo : ℝ) p * QPoly.eval (I.hi : ℝ) p < 0 := by
    rw [eval_cast I.lo p, eval_cast I.hi p]
    exact_mod_cast hprod
  have hc : ContinuousOn (fun x : ℝ => QPoly.eval x p) (Set.Icc (I.lo : ℝ) I.hi) :=
    (eval_real_continuous p).continuousOn
  rcases mul_neg_iff.mp hs with ⟨hpos,hneg⟩|⟨hneg,hpos⟩
  · exact intermediate_value_Icc' hab hc ⟨hneg.le,hpos.le⟩
  · exact intermediate_value_Icc hab hc ⟨hneg.le,hpos.le⟩

def RealFrame (side : Side) (roots : List ℝ) : Prop :=
  List.Forall₂ (fun box z => box.Contains z ∧ QPoly.eval z side.rootPolynomial = 0)
    side.boxes roots

theorem real_frames_exist (side : Side) : ∃ roots, RealFrame side roots := by
  have h := root_brackets side
  unfold RealFrame
  generalize side.boxes = boxes at h ⊢
  induction boxes with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z,hz⟩ := bracket_sound _ _ hb
    obtain ⟨zs,hzs⟩ := ih hs
    exact ⟨z::zs,List.Forall₂.cons hz hzs⟩

def mask : List Bool → ℕ
  | [] => 0
  | b::bs => Nat.bit b (mask bs)

noncomputable def signMask (roots : List ℝ) (p : QPoly) : ℕ :=
  mask (roots.map fun z => decide (QPoly.eval z p < 0))

def collect {A B : Type*} (f : A → Option B) : List A → Option (List B)
  | [] => some []
  | a::as => do
    let b ← f a
    let bs ← collect f as
    pure (b::bs)

def checkedSigns (boxes : List Bounds) (p : QPoly) : Option (List Bool) :=
  collect (fun b => (b.eval p).sign) boxes

def checkedMask (boxes : List Bounds) (p : QPoly) : Option ℕ :=
  (checkedSigns boxes p).map mask

private theorem checkedSigns_sound {boxes : List Bounds} {roots : List ℝ}
    (hr : List.Forall₂ Bounds.Contains boxes roots) {p : QPoly} {sgns : List Bool}
    (h : checkedSigns boxes p = some sgns) :
    roots.map (fun z => decide (QPoly.eval z p < 0)) = sgns := by
  induction hr generalizing sgns with
  | nil => simpa [checkedSigns, collect] using h.symm
  | @cons I z is zs hz _ ih =>
    cases hs : (I.eval p).sign with
    | none => simp [checkedSigns, hs, collect] at h
    | some sign =>
      cases ht : checkedSigns is p with
      | none => simp [checkedSigns, collect, hs, show collect (fun b => (b.eval p).sign) is = none from ht] at h
      | some tail =>
        have hg : sgns = sign::tail := by
          have ht' := ht
          unfold checkedSigns at ht'
          simpa [checkedSigns, collect, hs, ht'] using h.symm
        rw [hg, List.map_cons, Bounds.sign_sound (Bounds.contains_eval hz p) hs, ih ht]

theorem checkedMask_sound {boxes : List Bounds} {roots : List ℝ}
    (hr : List.Forall₂ Bounds.Contains boxes roots) {p : QPoly} {n : ℕ}
    (h : checkedMask boxes p = some n) : signMask roots p = n := by
  unfold checkedMask at h
  cases hs : checkedSigns boxes p with
  | none => simp [hs] at h
  | some signs =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    rw [signMask, checkedSigns_sound hr hs, h]

def Witness.representativeCoeffs (d : ℤ) (θ : QPoly) : Witness → QPoly
  | .branch => QPoly.scale (-d) θ
  | .real x | .rational x .. => QPoly.scale d (QPoly.sub [x] θ)
  | .quadratic a b x y .. =>
    let z := QPoly.sub [x] θ
    QPoly.sub (QPoly.add (QPoly.pow z 2) (QPoly.scale (b*y : ℤ) z)) [(a*y^2 : ℤ)]

theorem Witness.eval_representativeCoeffs {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℤ) (θ : QPoly) (z : R) (w : Witness) :
    QPoly.eval z (w.representativeCoeffs d θ) =
      w.squareclassRepresentative d (QPoly.eval z θ) := by
  cases w <;> simp [Witness.representativeCoeffs, Witness.squareclassRepresentative]; ring

def Run.realRow (r : Run) : LocalRow := r.localRows.headD ⟨0,0,[],[],[]⟩

def Run.realProjection (r : Run) : Bool :=
  let boxes := r.side.boxes
  let reps := r.realRow.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta)
  let w := collect (checkedMask boxes) reps
  let g := collect (checkedMask boxes) r.generators
  let l := collect (checkedMask boxes) r.labels
  match w,g,l with
  | some w, some g, some l => r.realRow.projectCheck w g l
  | _,_,_ => false

theorem archived_real_projections :
    Archive.allRuns.all Run.realProjection = true := by decide +kernel

private theorem checkedMasks_sound {boxes : List Bounds} {roots : List ℝ}
    (hr : List.Forall₂ Bounds.Contains boxes roots) {ps : List QPoly} {ns : List ℕ}
    (h : collect (checkedMask boxes) ps = some ns) :
    ps.map (signMask roots) = ns := by
  induction ps generalizing ns with
  | nil => simpa [collect] using h.symm
  | cons p ps ih =>
    cases hp : checkedMask boxes p with
    | none => simp [collect, hp] at h
    | some n =>
      cases ht : collect (checkedMask boxes) ps with
      | none => simp [collect, hp, ht] at h
      | some tail =>
        have hh : n::tail = ns := by simpa [collect, hp, ht] using h
        rw [← hh, List.map_cons, checkedMask_sound hr hp, ih ht]

theorem Run.realProjection_sound {r : Run} (h : r.realProjection = true)
    {roots : List ℝ} (hr : RealFrame r.side roots) :
    Projected r.realRow
      (r.realRow.witnesses.map fun w => signMask roots (w.representativeCoeffs r.twist r.side.theta))
      (r.generators.map (signMask roots)) (r.labels.map (signMask roots)) := by
  let reps := r.realRow.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta)
  have hframe : List.Forall₂ Bounds.Contains r.side.boxes roots :=
    hr.imp (fun _ _ h => h.1)
  cases hw : collect (checkedMask r.side.boxes) reps with
  | none => simp [Run.realProjection, reps, hw] at h
  | some w =>
    cases hg : collect (checkedMask r.side.boxes) r.generators with
    | none => simp [Run.realProjection, reps, hw, hg] at h
    | some g =>
      cases hl : collect (checkedMask r.side.boxes) r.labels with
      | none => simp [Run.realProjection, reps, hw, hg, hl] at h
      | some l =>
        have hc : r.realRow.projectCheck w g l = true := by
          simpa [Run.realProjection, reps, hw, hg, hl] using h
        have hw' : reps.map (signMask roots) = w := checkedMasks_sound hframe hw
        rw [← checkedMasks_sound hframe hg, ← checkedMasks_sound hframe hl,
          ← hw', List.map_map] at hc
        exact LocalRow.projectCheck_sound hc

theorem archived_real_rows_sound {r : Run} (hr : r ∈ Archive.allRuns) :
    ∃ roots, RealFrame r.side roots ∧ Projected r.realRow
      (r.realRow.witnesses.map fun w => signMask roots (w.representativeCoeffs r.twist r.side.theta))
      (r.generators.map (signMask roots)) (r.labels.map (signMask roots)) := by
  obtain ⟨roots,hf⟩ := real_frames_exist r.side
  exact ⟨roots,hf, Run.realProjection_sound
    (List.all_eq_true.mp archived_real_projections r hr) hf⟩

end Seven.Descent



