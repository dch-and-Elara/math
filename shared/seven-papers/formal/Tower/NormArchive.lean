import Tower.NormCoordinates
import Descent.GlobalReal
import Descent.GlobalTwoRows

namespace Seven.Tower.Norm
open Seven.Descent Seven.Mumford
open Seven.Descent.Global (atPlace imageOf witness_coeffs)
noncomputable section

abbrev Squareclasses (a : Side) (p : ℕ) := Additive (Global.Fibre a p)

theorem squareclasses_two (a : Side) (p : ℕ) (x : Squareclasses a p) : x+x = 0 := by
  cases p with
  | zero => change x.toMul * x.toMul = 1; funext v; exact Global.sq_id _
  | succ p => change x.toMul * x.toMul = 1; funext v; exact Global.sq_id _

structure ArchiveValues {p : ℕ} (r : Run) (ws : List Witness)
    (d : Decoder (Squareclasses r.side p)) (ms : List ℕ) : Prop where
  width : ∀ m ∈ ms, m < 2^d.width
  values : ws.map (fun w => Additive.ofMul
    (atPlace r.side p (w.representativeCoeffs r.twist r.side.theta))) = ms.map d.read

namespace ArchiveValues

theorem points {p : ℕ} {r : Run} {ws : List Witness}
    {d : Decoder (Squareclasses r.side p)} {ms : List ℕ}
    (h : ArchiveValues r ws d ms) {A : Type} [AddCommGroup A] (k : A →+ Squareclasses r.side p)
    (eval : ∀ w ∈ ws, Additive.ofMul (atPlace r.side p
      (w.representativeCoeffs r.twist r.side.theta)) ∈ k.range)
    [Finite (twice A).ker] (w : ℝ) (pos : 0 < w)
    (volume : ((twice A).range.index : ℝ) * w^2 = Nat.card (twice A).ker)
    (bound : (Nat.card (twice A).ker : ℝ) ≤ (spanOf ms).length * w^2) : RowPoints d k ms := by
  apply RowPoints.of_volume h.width _ w pos volume bound
  intro m hm
  have hu : d.read m ∈ ms.map d.read := List.mem_map.mpr ⟨m,hm,rfl⟩
  rw [← h.values] at hu
  obtain ⟨v,hv,e⟩ := List.mem_map.mp hu
  exact e ▸ eval v hv

end ArchiveValues

def realDecoder {a : Side} {xs : List ℝ} (h : RealFrame a xs) : Decoder (Squareclasses a 0) where
  width := xs.length
  read n := Additive.ofMul (Global.realDecode h n)
  zero := by
    change Global.realDecode h 0 = 1
    funext v
    change Global.signClass (Nat.testBit 0 _) = (1 : Global.Sq ℝ)
    simp [Global.signClass]
  xor m n := by
    change Global.realDecode h (m ^^^ n) = Global.realDecode h m * Global.realDecode h n
    funext v
    change Global.signClass ((m ^^^ n).testBit _) = Global.signClass (m.testBit _) *
      Global.signClass (n.testBit _)
    rw [Nat.testBit_xor,Global.signClass_xor]
  inj := Global.real_decode_inj h

theorem real_values_checked {r : Run} {xs : List ℝ} (h : RealFrame r.side xs)
    (ok : ∀ w ∈ r.realRow.witnesses, (checkedMask r.side.boxes
      (w.representativeCoeffs r.twist r.side.theta)).isSome) :
    ArchiveValues r r.realRow.witnesses (realDecoder h) (real r) := by
  let qs := r.realRow.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta)
  have e : qs.map (signMask xs) = real r := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    have hc := ok w hw
    generalize he : checkedMask r.side.boxes (w.representativeCoeffs r.twist r.side.theta) = m at hc ⊢
    cases m with
    | none => simp at hc
    | some m => exact checkedMask_sound (h.imp (fun _ _ hz => hz.1)) he
  obtain ⟨hlt,hv⟩ := Global.real_values h qs
  rw [e] at hlt hv
  refine ⟨hlt,?_⟩
  simpa only [qs,List.map_map,Function.comp_def,realDecoder] using
    congrArg (List.map Additive.ofMul) hv

def dyadicDecoder (a : Side) : Decoder (Squareclasses a 2) where
  width := 6
  read n := Additive.ofMul (Global.Dya.decode a n)
  zero := Global.Dya.decode_zero a
  xor := Global.Dya.decode_add a
  inj := Global.Dya.decode_inj a

private theorem dyadic_masks_eq {f : DyadicPlace} {qs : List QPoly} {cs : List DyadicValue}
    {ms : List ℕ} (h : allMasks f qs cs = some ms) :
    ms = cs.map (fun c => c.exponent % 2 + 2*c.unitBits) := by
  induction qs generalizing cs ms with
  | nil => cases cs <;> simpa [allMasks] using h.symm
  | cons q qs ih =>
    cases cs with
    | nil => simp [allMasks] at h
    | cons c cs =>
      cases hq : c.getMask f q with
      | none => simp [allMasks,hq] at h
      | some m =>
        cases ht : allMasks f qs cs with
        | none => simp [allMasks,hq,ht] at h
        | some ns =>
          simp [allMasks,hq,ht] at h
          rw [← h,(Global.Dya.getMask_sound hq).2,ih ht]
          rfl

theorem dyadic_values_checked (c : DyadicArchive.CheckedRow) (hc : c ∈ DyadicArchive.rows) :
    ArchiveValues (p := 2) c.run c.run.localRows[c.index].witnesses
      (dyadicDecoder c.run.side) (dyadic c.certificate) := by
  obtain ⟨_,_,w,g,l,hm,_⟩ := c.sound
  have hside : c.run.side = c.place.side :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp c.projection_checked).1).2.1
  have chk := List.all_eq_true.mp Global.Dya.checks_all c hc
  simp only [Global.Dya.checkRow,List.all_append,Bool.and_eq_true] at chk
  let ws := c.run.localRows[c.index].witnesses.map
    (Witness.representativeCoeffs c.run.twist c.run.side.theta)
  change (do
    let x ← allMasks c.place ws c.certificate.witnessValues
    let y ← allMasks c.place c.run.generators c.certificate.generatorValues
    let z ← allMasks c.place c.run.labels c.certificate.labelValues
    pure (x,y,z)) = some (w,g,l) at hm
  cases hw : allMasks c.place ws c.certificate.witnessValues <;> simp [hw] at hm
  cases hg : allMasks c.place c.run.generators c.certificate.generatorValues <;> simp [hg] at hm
  cases hl : allMasks c.place c.run.labels c.certificate.labelValues <;> simp [hl] at hm
  obtain ⟨rfl,rfl,rfl⟩ := hm
  obtain ⟨hb,hv⟩ := Global.Dya.masks_sound hw (hside ▸ chk.1)
  rw [dyadic_masks_eq hw] at hb hv
  refine ⟨hb,?_⟩
  simp only [ws,List.map_map,Function.comp_def] at hv
  simp only [dyadic,dyadicDecoder]
  rw [hside] at *
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map Additive.ofMul) hv

def oddDecoder {a : Side} {p : ℕ} {fs : List OddFactor} (d : Global.OddFrame a (p+1) fs) :
    Decoder (Squareclasses a (p+1)) where
  width := 2*fs.length
  read n := Additive.ofMul (d.decode n)
  zero := d.zero
  xor := d.add
  inj := d.inj

private def oddBits (vs : List OddValue) : ℕ := vs.foldr
  (fun v n => ((v.division.map Prod.fst).getD 0)%2 + 2*v.bit.toNat + 4*n) 0

private theorem product_bits {v : OddPlace} {q : QPoly} {fs : List OddFactor}
    {cs : List OddValue} {m : ℕ} (h : oddProductMask v q fs cs = some m) : m = oddBits cs := by
  induction fs generalizing cs m with
  | nil => cases cs <;> simpa [oddProductMask,oddBits] using h.symm
  | cons f fs ih =>
    cases cs with
    | nil => simp [oddProductMask] at h
    | cons c cs =>
      cases hc : c.getMask v f q with
      | none => simp [oddProductMask,hc] at h
      | some b =>
        cases ht : oddProductMask v q fs cs with
        | none => simp [oddProductMask,hc,ht] at h
        | some ms =>
          have hb : b = ((c.division.map Prod.fst).getD 0)%2 + 2*c.bit.toNat := by
            cases he : c.division with
            | none =>
              simp [OddValue.getMask,he] at hc ⊢
              exact hc.2.symm
            | some t =>
              obtain ⟨e,u⟩ := t
              simp [OddValue.getMask,he] at hc ⊢
              exact hc.2.symm
          simp [oddProductMask,hc,ht] at h
          rw [← h,hb,ih ht]
          rfl

private theorem odd_masks_eq {v : OddPlace} {qs : List QPoly} {cs : List (List OddValue)}
    {ms : List ℕ} (h : oddMasks v qs cs = some ms) : ms = cs.map oddBits := by
  induction qs generalizing cs ms with
  | nil => cases cs <;> simpa [oddMasks] using h.symm
  | cons q qs ih =>
    cases cs with
    | nil => simp [oddMasks] at h
    | cons c cs =>
      cases hq : oddProductMask v q v.factors c with
      | none => simp [oddMasks,hq] at h
      | some m =>
        cases ht : oddMasks v qs cs with
        | none => simp [oddMasks,hq,ht] at h
        | some ns =>
          simp [oddMasks,hq,ht] at h
          rw [← h,product_bits hq,ih ht]
          rfl

/-- The same frame can be used for distinct twists by naming the factor
list explicitly. The archive supplies the evaluations on that frame. -/
theorem odd_values_checked (c : OddArchive.CheckedRow) (hc : c ∈ OddArchive.rows)
    {p : ℕ} {fs : List OddFactor} (place : c.place = ⟨c.run.side,p+1,fs⟩)
    (d : Global.OddFrame c.run.side (p+1) fs) :
    ArchiveValues c.run c.run.localRows[c.index].witnesses (oddDecoder d) (odd c) := by
  obtain ⟨_,_,w,g,l,hm,_⟩ := c.sound
  have h := List.all_eq_true.mp Global.extra_verified c hc
  simp only [Global.extraRow,Bool.and_eq_true,decide_eq_true_eq,place] at h
  let ws := c.run.localRows[c.index].witnesses.map
    (Witness.representativeCoeffs c.run.twist c.run.side.theta)
  unfold OddRow.masks at hm
  change (do
    let x ← oddMasks c.place ws c.certificate.witnesses
    let y ← oddMasks c.place c.run.generators c.certificate.generators
    let z ← oddMasks c.place c.run.labels c.certificate.labels
    pure (x,y,z)) = some (w,g,l) at hm
  rw [place] at hm
  cases hw : oddMasks ⟨c.run.side,p+1,fs⟩ ws c.certificate.witnesses <;> simp [hw] at hm
  cases hg : oddMasks ⟨c.run.side,p+1,fs⟩ c.run.generators c.certificate.generators <;>
    simp [hg] at hm
  cases hl : oddMasks ⟨c.run.side,p+1,fs⟩ c.run.labels c.certificate.labels <;> simp [hl] at hm
  obtain ⟨rfl,rfl,rfl⟩ := hm
  obtain ⟨hb,hv⟩ := d.masks ws c.certificate.witnesses _ h.1.2 hw
  rw [odd_masks_eq hw] at hb hv
  refine ⟨hb,?_⟩
  simpa only [ws,odd,oddBits,oddDecoder,List.map_map,Function.comp_def] using
    congrArg (List.map Additive.ofMul) hv

end
#print axioms real_values_checked
#print axioms dyadic_values_checked
#print axioms odd_values_checked
end Seven.Tower.Norm
