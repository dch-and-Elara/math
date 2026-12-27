import Tower.UniformArchive
import Tower.UniformLocalGeometry

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Packets
open Seven.Tower.LocalGlobal
noncomputable section

def baseTwist (u v : Bool) : ℤ :=
  (if u then -79 else 1) * (if v then -1617299 else 1)

def oldPlaces (u v : Bool) : List ℕ :=
  [2,3,11,71] ++ (if u then [79] else []) ++ (if v then [19,85121] else [])

def selection (S : Finset ℕ) (h : S.Nonempty) : Fin (S.card-1+1) ↪o ℕ :=
  S.orderEmbOfFin (by have := h.card_pos; omega)

lemma selection_range (S : Finset ℕ) (h : S.Nonempty) : Set.range (selection S h) = S :=
  S.range_orderEmbOfFin _

lemma selection_prod (D : Data) (S : Finset ℕ) (h : S.Nonempty) :
    (∏ i, family D (selection S h) i) = ∏ j ∈ S, D.P j * D.Q j := by
  classical
  rw [pair_prod,← Finset.prod_mul_distrib]
  change (∏ i, D.P (selection S h i) * D.Q (selection S h i)) = _
  calc
    _ = ∏ j ∈ Finset.univ.map (selection S h).toEmbedding, D.P j * D.Q j :=
      (Finset.prod_map Finset.univ (selection S h).toEmbedding (fun j => D.P j * D.Q j)).symm
    _ = _ := congrArg (fun t : Finset ℕ => ∏ j ∈ t, D.P j * D.Q j) (S.map_orderEmbOfFin_univ _)

lemma valid_oldPlaces (u v : Bool) : Valid (oldPlaces u v) := by
  cases u <;> cases v <;>
    refine ⟨?_,by decide⟩ <;>
    intro p h <;> simp [oldPlaces,support] at h ⊢ <;> tauto

lemma oldPlaces_bound (u v : Bool) : ∀ p ∈ oldPlaces u v, p < 797 ∨ p = 85121 := by
  cases u <;> cases v <;> intro p h <;> simp [oldPlaces] at h <;> omega

lemma oldPlaces_prod (u v : Bool) :
    (oldPlaces u v).prod = 2*3*11*71*(baseTwist u v).natAbs := by
  cases u <;> cases v <;> decide +kernel

lemma oldPlaces_away (u v : Bool) (p : ℕ) (hp : p.Prime) (h : p ∉ oldPlaces u v) :
    ¬p ∣ 2*3*11*71*(baseTwist u v).natAbs := by
  rw [← oldPlaces_prod]
  generalize hx : oldPlaces u v = t at *
  have valid : Valid t := hx ▸ valid_oldPlaces u v
  clear hx
  induction t with
  | nil => simpa using hp.ne_one
  | cons a t ih =>
    rw [List.prod_cons,hp.dvd_mul,not_or]
    have prime := rational_prime (valid.subset a (by simp))
    exact ⟨fun e => h (List.mem_cons.mpr (.inl ((Nat.dvd_prime prime).mp e |>.resolve_left hp.ne_one))),
      ih (fun e => h (List.mem_cons_of_mem _ e))
        ⟨fun p e => valid.subset p (List.mem_cons_of_mem _ e), (List.nodup_cons.mp valid.nodup).2⟩⟩

lemma branch_oldPlaces (u v : Bool) : Supported (oldPlaces u v) (branchClass (baseTwist u v)) := by
  apply branch_supported (valid_oldPlaces u v)
  intro p hp h
  have h0 := oldPlaces_away u v p hp h
  intro div
  rw [hp.dvd_mul] at div
  rcases div with hτ | h297
  · exact h0 (hp.dvd_mul.mpr (.inr (hp.dvd_of_dvd_pow hτ)))
  · rw [show (297 : ℕ) = 3^3*11 by decide,hp.dvd_mul] at h297
    rcases h297 with h3 | h11
    · exact h0 (hp.dvd_mul.mpr (.inl (hp.dvd_mul.mpr (.inl (hp.dvd_mul.mpr
        (.inl (hp.dvd_mul.mpr (.inr (hp.dvd_of_dvd_pow h3)))))))))
    · exact h0 (hp.dvd_mul.mpr (.inl (hp.dvd_mul.mpr (.inl (hp.dvd_mul.mpr (.inr h11))))))

def branchW (u v : Bool) : Bool → Old .B (oldPlaces u v) :=
  branchLift (baseTwist u v) (branch_oldPlaces u v)

theorem branchW_injective (u v : Bool) : Function.Injective (branchW u v) :=
  branchLift_injective (by cases u <;> cases v <;> decide) _

lemma first_side (a : Side) (u v : Bool) : (firstRun a u v).side = a := by
  cases a <;> cases u <;> cases v <;> rfl

def firstSelection : Fin 1 ↪o ℕ :=
  ({0} : Finset ℕ).orderEmbOfFin (by simp)

lemma firstFamily (D : Data) (c : Bool) :
    family D firstSelection (0,c) = if c then 1181 else 797 := by
  have h : firstSelection 0 = 0 := Finset.orderEmbOfFin_singleton 0 0
  cases c <;> simp [family,Data.P,Data.Q,h]

lemma firstFamily_supported (D : Data) (i : Index 1) : family D firstSelection i ∈ support := by
  obtain ⟨j,c⟩ := i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [firstFamily]
  cases c <;> decide

lemma firstTwist (D : Data) (a : Side) (u v : Bool) :
    (firstRun a u v).twist.natAbs = (baseTwist u v).natAbs * ∏ i, family D firstSelection i := by
  rw [pair_prod,Fin.prod_univ_one,Fin.prod_univ_one,firstFamily,firstFamily]
  cases a <;> cases u <;> cases v <;> decide +kernel

section Seed
open Seven.Descent.Archive

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ q, AddCommGroup (L q)]
    {loc : ∀ q, G →+ L q} {δ : H →+ G}

def archivedImage {r : Run} {a : Side} (A : DescentMaps loc δ r) (side : r.side = a) :
    (p : ℕ) → Subgroup (Fibre a p) :=
  cast (congrArg (fun a => (p : ℕ) → Subgroup (Fibre a p)) side) A.kummer

lemma archivedImage_branch {r : Run} {a : Side} {ps : List ℕ} (A : DescentMaps loc δ r)
    (side : r.side = a) (valid : Valid ps) {y extra : Class a}
    (nz : -(r.twist : K a) * Global.theta a ≠ 0)
    (representative : cl (-(r.twist : K a) * Global.theta a) = y*extra)
    (square : ∀ p, p = 0 ∨ p ∈ ps → localize a p extra = 1) :
    OldLocal (archivedImage A side) ps y := by
  subst a
  exact archive_branch_old A valid nz representative square

def archivedBImage (u v : Bool) (A : DescentMaps loc δ (firstRun .B u v)) :
    (p : ℕ) → Subgroup (Fibre .B p) :=
  archivedImage A (first_side .B u v)

lemma archived_branch_local (u v : Bool) (A : DescentMaps loc δ (firstRun .B u v))
    (rat_same : ∀ p, p = 0 ∨ p ∈ oldPlaces u v →
      localize .B p (rat .B 1181) = localize .B p (rat .B 797)) :
    OldLocal (archivedBImage u v A) (oldPlaces u v) (branchClass (baseTwist u v)) := by
  have square : ∀ p, p = 0 ∨ p ∈ oldPlaces u v →
      localize .B p (rat .B 797 * rat .B 1181) = 1 := by
    intro p hp
    rw [map_mul,rat_same p hp,← map_mul,sq_id,map_one]
  have theta : Global.theta .B = (thetaB : K .B) := by decide +kernel
  have theta_ne : Global.theta .B ≠ 0 := by
    rw [theta]
    decide +kernel
  have twist : (firstRun .B u v).twist = baseTwist u v * 941257 := by
    cases u <;> cases v <;> decide +kernel
  refine archivedImage_branch A (first_side .B u v) (valid_oldPlaces u v) ?_ ?_ square
  · rw [twist]
    exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by
      cases u <;> cases v <;> decide))) theta_ne
  · rw [twist,theta]
    exact pair_branch_value (by cases u <;> cases v <;> decide)

theorem archived_hands (u v : Bool) (A : DescentMaps loc δ (firstRun .B u v))
    (seed : Bool → Class .B) (p q : Class .B →* Sign)
    (rat_same : ∀ l, l = 0 ∨ l ∈ oldPlaces u v →
      localize .B l (rat .B 1181) = localize .B l (rat .B 797))
    (marked : p (branchClass (baseTwist u v)) = 1 ∧ q (branchClass (baseTwist u v)) = 1) :
    ∀ i, BSeedTest (archivedBImage u v A) seed (branchW u v i) false false ∧
      readBit (p (branchW u v i).val) = false ∧ readBit (q (branchW u v i).val) = false :=
  branch_hands _ _ _ seed p q (archived_branch_local u v A rat_same) marked

end Seed

section Entry
variable {HJ GJ HB GB : Type} [AddCommGroup HJ] [AddCommGroup GJ] [AddCommGroup HB] [AddCommGroup GB]
  {LJ LB : PlaceQ → Type*} [∀ q, AddCommGroup (LJ q)] [∀ q, AddCommGroup (LB q)]
  {locJ : ∀ q, GJ →+ LJ q} {locB : ∀ q, GB →+ LB q}
  {δJ : HJ →+ GJ} {δB : HB →+ GB}

variable {u v : Bool} {m : ℕ} (D : Data) (e : Fin (m+1) ↪o ℕ)

abbrev JGeometry (d : ℤ) :=
  UniformDescent (ps := oldPlaces u v) .J d (family D e) (fun _ => Coord) locJ δJ

abbrev BGeometry (d : ℤ) :=
  UniformDescent (ps := oldPlaces u v) .B d (family D e) (fun _ => SplitCoord) locB δB

variable {d : ℤ}

structure JPacket (A : JGeometry (u:=u) (v:=v) (locJ:=locJ) (δJ:=δJ) D e d)
    (V : (p : ℕ) → Subgroup (Fibre .J p)) (η : Old .J (oldPlaces u v) → Bool) where
  inert : ∀ i, Prime (family D e i : O .J)
  chart : JChart A inert
  norm : ∀ i y, readBit (chart.unit i y.val) = η y
  same : ∀ p, p = 0 ∨ p ∈ oldPlaces u v → A.oldImage p = V p
  rational : ∀ p, p = 0 ∨ p ∈ oldPlaces u v → ∀ i,
    localize .J p (rat .J (family D e i)) = localize .J p (rat .J 797)

structure BPacket (A : BGeometry (u:=u) (v:=v) (locB:=locB) (δB:=δB) D e d)
    (V : (p : ℕ) → Subgroup (Fibre .B p)) (z : Bool → Class .B)
    (p q : Old .B (oldPlaces u v) → Bool) where
  gen : Index (m+1) → O .B
  split : ∀ i, Split (family D e i) (gen i)
  chart : BChart A split
  cross : ∀ i j, j ≠ i → (chart.coords i).unit false (image (gen j)) =
    tok (D.edge (family D e j) (family D e i))
  normBit : Old .B (oldPlaces u v) → Bool
  norm : ∀ i y, readBit ((chart.coords i).normUnit y.val) = normBit y
  mark : ∀ i y, readBit ((chart.coords i).unit false y.val) = if i.2 then q y else p y
  zero : ∀ i, chart.diag A split i = false
  same : ∀ p, p = 0 ∨ p ∈ oldPlaces u v → A.oldImage p = V p
  rational : ∀ p, p = 0 ∨ p ∈ oldPlaces u v → ∀ i,
    localize .B p (rat .B (family D e i)) = localize .B p (rat .B 797)
  ray : ∀ p, p = 0 ∨ p ∈ oldPlaces u v → ∀ i,
    localize .B p (image (gen i)) = localize .B p (z i.2)

variable {D e}

def JPacket.rows {A : JGeometry (u:=u) (v:=v) (locJ:=locJ) (δJ:=δJ) D e d} {V η}
    (P : JPacket D e A V η) (batch : Batch (oldPlaces u v) (family D e))
    (twist : d.natAbs = (baseTwist u v).natAbs * ∏ i, family D e i) :
    selmer locJ δJ ≃ JRows (JSeedTest V η) m :=
  (jFlat A (valid_oldPlaces u v) batch P.inert P.chart (0,false)
    (fun p hp h hn => support_product _ _ (oldPlaces_away u v) twist p hp h hn batch.prime)
    V η P.norm P.same P.rational).trans (jRows _ _)

def BPacket.rows {A : BGeometry (u:=u) (v:=v) (locB:=locB) (δB:=δB) D e d} {V z p q}
    (P : BPacket D e A V z p q) (batch : Batch (oldPlaces u v) (family D e))
    (twist : d.natAbs = (baseTwist u v).natAbs * ∏ i, family D e i) :
    selmer locB δB ≃ BRows (BSeedTest V z) p q m :=
  pairedB D e P.split A (valid_oldPlaces u v) batch P.chart P.cross
    (fun p hp h hn => support_product _ _ (oldPlaces_away u v) twist p hp h hn batch.prime)
    V z P.normBit p q P.norm P.mark P.zero P.same P.rational P.ray

theorem pairedCounts {AJ : JGeometry (u:=u) (v:=v) (locJ:=locJ) (δJ:=δJ) D e d}
    {AB : BGeometry (u:=u) (v:=v) (locB:=locB) (δB:=δB) D e d} {VJ VB η z p q}
    (J : JPacket D e AJ VJ η) (B : BPacket D e AB VB z p q)
    (batch : Batch (oldPlaces u v) (family D e))
    (twist : d.natAbs = (baseTwist u v).natAbs * ∏ i, family D e i)
    (seedJ : Nat.card (JBase (JSeedTest VJ η)) = Seven.Tower.Matrix.ways (packetColumns u v).1 0)
    (seedB : Nat.card (BBase (BSeedTest VB z) p q) = Seven.Tower.Matrix.ways (packetColumns u v).2.1 0)
    (hands : ∀ i, BSeedTest VB z (branchW u v i) false false ∧
      p (branchW u v i) = false ∧ q (branchW u v i) = false) :
    Nat.card (selmer locJ δJ) = 2^((packetColumns u v).2.2+1+2*m) ∧
      Nat.card (selmer locB δB) = 2 := by
  have base := seedB.trans (packet_counts u v).2
  constructor
  · rw [Nat.card_congr (J.rows batch twist),count_J,seedJ,(packet_counts u v).1,← pow_add]
  · rw [Nat.card_congr (B.rows batch twist),Nat.card_congr (reduceB _ _ _ m
      (zero_seed _ _ _ base _ (branchW_injective u v) hands)),base]

/-- Counting entry for the selected twist. The two seed equivalences
are the one-pair applications of the same localization construction.
The archived row evidence supplies their cardinalities. -/
theorem archivePairedCounts
    {HSJ GSJ HSB GSB : Type} [AddCommGroup HSJ] [AddCommGroup GSJ]
    [AddCommGroup HSB] [AddCommGroup GSB]
    {LSJ LSB : PlaceQ → Type*} [∀ p, AddCommGroup (LSJ p)] [∀ p, AddCommGroup (LSB p)]
    {locSJ : ∀ p, GSJ →+ LSJ p} {δSJ : HSJ →+ GSJ}
    {locSB : ∀ p, GSB →+ LSB p} {δSB : HSB →+ GSB}
    {AJ : JGeometry (u:=u) (v:=v) (locJ:=locJ) (δJ:=δJ) D e d}
    {AB : BGeometry (u:=u) (v:=v) (locB:=locB) (δB:=δB) D e d}
    {VJ η z p q}
    (SJ : DescentMaps locSJ δSJ (firstRun .J u v))
    (SB : DescentMaps locSB δSB (firstRun .B u v))
    (J : JPacket D e AJ VJ η) (B : BPacket D e AB (archivedBImage u v SB) z p q)
    (batch : Batch (oldPlaces u v) (family D e))
    (twist : d.natAbs = (baseTwist u v).natAbs * ∏ i, family D e i)
    (seedJ : selmer locSJ δSJ ≃ JRows (JSeedTest VJ η) 0)
    (seedB : selmer locSB δSB ≃ BRows (BSeedTest (archivedBImage u v SB) z) p q 0)
    (ℓP ℓQ : Class .B →* Sign)
    (markP : ∀ y, p y = readBit (ℓP y.val)) (markQ : ∀ y, q y = readBit (ℓQ y.val))
    (rational : ∀ l, l = 0 ∨ l ∈ oldPlaces u v →
      localize .B l (rat .B 1181) = localize .B l (rat .B 797))
    (marked : ℓP (branchClass (baseTwist u v)) = 1 ∧ ℓQ (branchClass (baseTwist u v)) = 1) :
    Nat.card (selmer locJ δJ) = 2^((packetColumns u v).2.2+1+2*m) ∧
      Nat.card (selmer locB δB) = 2 := by
  apply pairedCounts J B batch twist
    (archive_jBase u v _ SJ seedJ) (archive_bBase u v _ _ _ SB seedB)
  intro i
  rw [markP,markQ]
  exact archived_hands u v SB z ℓP ℓQ rational marked i

end Entry

#print axioms JPacket.rows
#print axioms BPacket.rows
#print axioms pairedCounts
#print axioms archivePairedCounts
end
end Seven.Tower.Uniform
