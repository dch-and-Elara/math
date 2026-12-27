import Tower.UniformDiagonalArithmetic

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Primes
open Seven.Tower.SignAction Seven.Tower.LocalGlobal Seven.Tower.Packets
noncomputable section

variable {B : Built} (F : FullPrimeFamily B) {u v : Bool}

include F in
theorem FullPrimeFamily.archive_rational_column (u v : Bool) :
    ∀ l, l = 0 ∨ l ∈ oldPlaces u v → localize .B l (rat .B 1181) = localize .B l (rat .B 797) :=
  F.old_column .B (scalarEmbeddings .B) u v (F.family.good_seed true)

include F in
theorem archive_seed_hands {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)] {loc : ∀ l, G →+ L l} {δ : H →+ G}
    (SB : DescentMaps loc δ (firstRun .B u v)) :
    ∀ i, BSeedTest (archivedBImage u v SB) seedClass (branchW u v i) false false ∧
      readBit (seedMark false (branchW u v i).val) = false ∧
      readBit (seedMark true (branchW u v i).val) = false :=
  archived_hands u v SB seedClass (seedMark false) (seedMark true) (F.archive_rational_column u v)
    ⟨seedMark_branch u v false, seedMark_branch u v true⟩

def selectedTwist (D : Data) (u v : Bool) (S : Finset ℕ) : ℤ :=
  baseTwist u v * ↑(∏ j ∈ S, D.P j * D.Q j)

variable {S : Finset ℕ} (hs : S.Nonempty)
variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)] {loc : ∀ l, G →+ L l} {δ : H →+ G}

def FullPrimeFamily.jPacket (E : OldEvaluation .J) (late : LateKummer .J E)
    (A : JGeometry (u := u) (v := v) (locJ := loc) (δJ := δ) F.family.D (selection S hs)
      (selectedTwist F.family.D u v S))
    (value : ∀ l, A.oldImage l = E.image (selectedTwist F.family.D u v S) l)
    (C : JChart A (F.family.paired_inert (selection S hs)))
    (norm : ∀ i (y : Old .J (oldPlaces u v)), C.unit i y.val =
      @rationalUnitSign (Seven.Tower.Uniform.family F.family.D (selection S hs) i)
        ⟨F.family.D.prime _ (family_ok _ _ i).1⟩ (normMap .J y.val)) :
    JPacket F.family.D (selection S hs) A (E.image (baseTwist u v * 941257)) fixedNorm where
  inert := F.family.paired_inert _
  chart := C
  norm i y := by
    let _ : Fact (Seven.Tower.Uniform.family F.family.D (selection S hs) i).Prime := ⟨F.family.D.prime _ (family_ok _ _ i).1⟩
    rw [norm]
    exact congrArg readBit (common_norm _ F (valid_oldPlaces u v)
      (oldPlaces_norm_basis u v) (family_ok _ _ i).1 y)
  same l hl := (value l).trans (actual_old_packet F .J E late u v S l hl)
  rational l hl i := F.old_column .J (scalarEmbeddings .J) u v (family_ok _ _ i).1 l hl

def FullPrimeFamily.bPacket (E : OldEvaluation .B) (late : LateKummer .B E)
    (A : BGeometry (u := u) (v := v) (locB := loc) (δB := δ) F.family.D (selection S hs)
      (selectedTwist F.family.D u v S))
    (value : ∀ l, A.oldImage l = E.image (selectedTwist F.family.D u v S) l)
    (C : BChart A (F.family.paired_split (selection S hs)))
    (norm : ∀ i (y : Old .B (oldPlaces u v)), (C.coords i).normUnit y.val =
      @rationalUnitSign (Seven.Tower.Uniform.family F.family.D (selection S hs) i)
        ⟨F.family.D.prime _ (family_ok _ _ i).1⟩ (normMap .B y.val))
    (reduceUnit : ∀ i (x : O .B), ¬ F.family.gen (Seven.Tower.Uniform.family F.family.D (selection S hs) i) ∣ x →
      (C.coords i).unit false (image x) =
        tok (nonsquare (FirstPair.principal (F.family.gen (Seven.Tower.Uniform.family F.family.D (selection S hs) i))) x))
    (zero : ∀ i, C.diag A _ i = false) :
    BPacket F.family.D (selection S hs) A (E.image (baseTwist u v * 941257)) seedClass
      (fun y => readBit (seedMark false y.val)) (fun y => readBit (seedMark true y.val)) where
  gen i := F.family.gen (Seven.Tower.Uniform.family F.family.D (selection S hs) i)
  split := F.family.paired_split _
  chart := C
  cross := F.family.paired_cross _ (fun i => (C.coords i).unit false) reduceUnit
  normBit := fixedNorm
  norm i y := by
    let _ : Fact (Seven.Tower.Uniform.family F.family.D (selection S hs) i).Prime := ⟨F.family.D.prime _ (family_ok _ _ i).1⟩
    rw [norm]
    exact congrArg readBit (common_norm _ F (valid_oldPlaces u v)
      (oldPlaces_norm_basis u v) (family_ok _ _ i).1 y)
  mark i y := by
    have h := F.family.paired_mark (valid_oldPlaces u v) (selection S hs) (oldPlaces_bound u v)
      (B.uniform_roots u v) (fun i => (C.coords i).unit false) seedMark reduceUnit seedMark_residue i y
    rcases i with ⟨i,c⟩
    cases c <;> exact h
  zero := zero
  same l hl := (value l).trans (actual_old_packet F .B E late u v S l hl)
  rational l hl i := F.old_column .B (scalarEmbeddings .B) u v (family_ok _ _ i).1 l hl
  ray l hl i := by
    have h := F.old_ray (valid_oldPlaces u v) (uniform_old_subset u v)
      (family_ok F.family.D (selection S hs) i).1 l hl
    have e := (family_ok F.family.D (selection S hs) i).2
    rw [F.family.side_eq] at e
    rw [e] at h
    exact h

#print axioms FullPrimeFamily.jPacket
#print axioms FullPrimeFamily.bPacket
end
end Seven.Tower.Uniform
