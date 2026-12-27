import Tower.UniformPair
import Descent.FirstPair

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
open Seven.Tower.Packets Seven.Tower.LocalGlobal NumberField
noncomputable section
set_option linter.unusedSectionVars false

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ q, AddCommGroup (L q)]
    {loc : ∀ q, G →+ L q} {δ : H →+ G} {r : Run} {ps : List ℕ}

def firstRun (a : Side) (u v : Bool) : Run :=
  match a,u,v with
  | .J,false,false => J5
  | .J,true,false => J6
  | .J,false,true => J7
  | .J,true,true => J8
  | .B,false,false => B5
  | .B,true,false => B6
  | .B,false,true => B7
  | .B,true,true => B8

lemma first_mem (a : Side) (u v : Bool) : firstRun a u v ∈ allRuns := by
  cases a <;> cases u <;> cases v
  · exact List.getElem_mem (l := allRuns) (n := 5) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 7) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 6) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 8) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 14) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 16) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 15) (by decide)
  · exact List.getElem_mem (l := allRuns) (n := 17) (by decide)

lemma first_nullity (u v : Bool) :
    2^(firstRun .J u v).nullity = Seven.Tower.Matrix.ways (packetColumns u v).1 0 ∧
    2^(firstRun .B u v).nullity = Seven.Tower.Matrix.ways (packetColumns u v).2.1 0 := by
  rw [(packet_counts u v).1,(packet_counts u v).2]
  cases u <;> cases v <;> decide +kernel

/-- Reuse the archived cohomology and local images at the first pair.
Only the choice of coordinates in the two new local fibres changes. -/
def archiveDescent {n : ℕ} {v : Index n → ℕ} {N : Index n → Type}
    [∀ i, CommGroup (N i)] (D : DescentMaps loc δ r)
    (oldSupport : Valid ps) (newSupport : ∀ i, v i ∈ support)
    (coords : ∀ i, Fibre r.side (v i) ≃* N i) :
    UniformDescent (ps := ps) r.side r.twist v N loc δ where
  rootKernel := D.rootKernel
  oldImage := D.kummer
  newLoc i := (coords i).toMonoidHom.comp (localize r.side (v i))
  newImage i := (D.kummer (v i)).map (coords i).toMonoidHom
  compareOld q x h := D.compare q (h.imp_right (oldSupport.subset _)) x
  compareNew i hp x := by
    rw [D.compare ⟨_,.inr hp⟩ (.inr (newSupport i)) x]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,eq⟩ => (coords i).injective eq ▸ h⟩
  good := D.good

def onePairJ {X : Type} (good : X → Bool → Prop) : JRows good 0 ≃ JBase good :=
  (absorb good 0).trans (Equiv.prodUnique _ _)

theorem archive_jBase {X : Type} (u v : Bool) (good : X → Bool → Prop)
    (D : DescentMaps loc δ (firstRun .J u v))
    (e : selmer loc δ ≃ JRows good 0) :
    Nat.card (JBase good) = Seven.Tower.Matrix.ways (packetColumns u v).1 0 := by
  rw [← Nat.card_congr (e.trans (onePairJ good)),selmer_card (first_mem _ _ _) D]
  exact (first_nullity u v).1

theorem archive_bBase {Y : Type} (u v : Bool) (old : Y → Bool → Bool → Prop) (p q : Y → Bool)
    (D : DescentMaps loc δ (firstRun .B u v))
    (e : selmer loc δ ≃ BRows old p q 0) :
    Nat.card (BBase old p q) = Seven.Tower.Matrix.ways (packetColumns u v).2.1 0 := by
  rw [← Nat.card_congr (e.trans (onePairB old p q)),selmer_card (first_mem _ _ _) D]
  exact (first_nullity u v).2

def thetaB : O .B := FirstPair.theta
def branchInt (τ : ℤ) : O .B := -(τ : O .B) * thetaB
def branchClass (τ : ℤ) : Class .B := image (branchInt τ)

lemma branch_norm (τ : ℤ) : Algebra.norm ℚ (branchInt τ : K .B) = (τ:ℚ)^4 * 297 := by
  have hd : Module.finrank ℚ (K .B) = 4 := degree .B
  have e : (branchInt τ : K .B) = ((-τ : ℤ) : K .B) * (thetaB : K .B) := by
    simp [branchInt]
  rw [e,map_mul,← show algebraMap ℚ (K .B) ((-τ : ℤ) : ℚ) = ((-τ : ℤ) : K .B) by simp,
    Algebra.norm_algebraMap,hd,show Algebra.norm ℚ (thetaB : K .B) = 297 from FirstPair.norm_theta,
    Int.cast_neg]
  ring

lemma branch_ne_zero {τ : ℤ} (ht : τ ≠ 0) : branchInt τ ≠ 0 := by
  intro h
  have e := branch_norm τ
  rw [h] at e
  change Algebra.norm ℚ (0 : K .B) = _ at e
  rw [Algebra.norm_zero] at e
  exact (mul_ne_zero (pow_ne_zero 4 (Int.cast_ne_zero.mpr ht)) (by norm_num)) e.symm

lemma branch_nontrivial {τ : ℤ} (ht : τ ≠ 0) : branchClass τ ≠ 1 := by
  intro e
  have hn := (branch_norm τ)
  have h := congrArg (normMap .B) e
  change normMap .B (cl (branchInt τ : K .B)) = normMap .B 1 at h
  rw [map_one,normMap_cl _ (fun e => branch_ne_zero ht (RingOfIntegers.ext e)),hn,
    cl_mul (pow_ne_zero _ (Int.cast_ne_zero.mpr ht)) (by norm_num),
    show (τ:ℚ)^4 = ((τ:ℚ)^2)*((τ:ℚ)^2) by ring,
    cl_mul (pow_ne_zero _ (Int.cast_ne_zero.mpr ht)) (pow_ne_zero _ (Int.cast_ne_zero.mpr ht)),
    sq_id,one_mul,cl_eq] at h
  have nonsq : ¬ IsSquare (297 : ℚ) := by
    change ¬ IsSquare ((297 : ℤ) : ℚ)
    rw [Rat.isSquare_intCast_iff]
    exact by decide +kernel
  exact nonsq h

lemma norm_dvd {p : ℕ} {g x : O .B} (hp : p.Prime) (hg : Prime g)
    (hpg : g ∣ (p : O .B)) (hx : g ∣ x) : p ∣ (Algebra.norm ℤ x).natAbs := by
  let I := ideal g
  let _ : I.IsMaximal := maximal hg
  let f := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  have hchar : CharP (O .B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpg))
  have e := (CharP.cast_eq_zero_iff (O .B ⧸ I) p (Ideal.absNorm I)).mp
    (by rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem I))
  have h := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr (Ideal.mem_span_singleton.mpr hx))
  have h' : I.absNorm ∣ (Algebra.norm ℤ x).natAbs := by
    simpa only [Ideal.absNorm_span_singleton] using h
  exact e.trans h'

lemma branch_supported {τ : ℤ} (valid : Valid ps)
    (outside : ∀ p, p.Prime → p ∉ ps → ¬p ∣ τ.natAbs^4*297) :
    Supported ps (branchClass τ) := by
  have norm : (Algebra.norm ℤ (branchInt τ)).natAbs = τ.natAbs^4 * 297 := by
    have eq : Algebra.norm ℤ (branchInt τ) = τ^4 * 297 := by
      apply Int.cast_injective (α := ℚ)
      rw [Algebra.coe_norm_int,branch_norm]
      push_cast
      rfl
    rw [eq,Int.natAbs_mul,Int.natAbs_pow]
    rfl
  apply (good_tests valid _).mpr
  intro p hp hps
  apply unram.mpr
  intro g hg hd
  exact vbit_unit hg (fun h => outside p hp hps (norm ▸ norm_dvd hp hg hd h))

def branchLift (τ : ℤ) (h : Supported ps (branchClass τ)) (b : Bool) : Old .B ps :=
  if b then ⟨branchClass τ,h⟩ else
    ⟨1,⟨1,one_ne_zero,by simp [image,cl_one],fun _ _ _ => by simp⟩⟩

lemma branchLift_injective {τ : ℤ} (ht : τ ≠ 0) (h : Supported ps (branchClass τ)) :
    Function.Injective (branchLift τ h) := by
  intro i j eq
  have e := congrArg Subtype.val eq
  cases i <;> cases j <;> simp only [branchLift,Bool.false_eq_true,ite_false,ite_true] at e
  · rfl
  · exact (branch_nontrivial ht e.symm).elim
  · exact (branch_nontrivial ht e).elim
  · rfl

lemma archive_branch_at {r : Run} (D : DescentMaps loc δ r) (p : ℕ) (hp : p = 0 ∨ p.Prime)
    (hs : p = 0 ∨ p ∈ support)
    (nz : Witness.squareclassRepresentative r.twist (theta r.side) .branch ≠ 0) :
    localize r.side p (witnessClass r .branch) ∈ D.kummer p :=
  D.point p hp hs .branch rfl (by simp [Witness.Point,Side.curve]) (by trivial) nz

theorem archive_branch_old (D : DescentMaps loc δ r) (valid : Valid ps)
    (nz : Witness.squareclassRepresentative r.twist (theta r.side) .branch ≠ 0)
    {y extra : Class r.side}
    (representative : witnessClass r .branch = y * extra)
    (square : ∀ p, p = 0 ∨ p ∈ ps → localize r.side p extra = 1) :
    OldLocal D.kummer ps y := by
  intro p hp
  have mem := archive_branch_at D p (hp.imp_right (fun h => rational_prime (valid.subset _ h)))
    (hp.imp_right (valid.subset _)) nz
  rw [representative,map_mul,square _ hp,mul_one] at mem
  exact mem

lemma pair_branch_value {τ : ℤ} (ht : τ ≠ 0) :
    cl (-((τ*941257 : ℤ) : K .B) * (thetaB : K .B)) =
      branchClass τ * (rat .B 797 * rat .B 1181) := by
  have nt : (branchInt τ : K .B) ≠ 0 := fun e => branch_ne_zero ht (RingOfIntegers.ext e)
  change cl (-((τ*941257 : ℤ) : K .B) * (thetaB : K .B)) =
    cl (branchInt τ : K .B) * (cl (797 : K .B) * cl (1181 : K .B))
  rw [← cl_mul (by norm_num : (797 : K .B) ≠ 0) (by norm_num : (1181 : K .B) ≠ 0),
     ← cl_mul nt (by norm_num)]
  congr 1
  push_cast
  simp [branchInt,map_mul,map_neg,map_intCast]
  ring

theorem branch_hands (τ : ℤ) (h : Supported ps (branchClass τ))
    (V : (p : ℕ) → Subgroup (Fibre .B p)) (z : Bool → Class .B)
    (p q : Class .B →* Sign)
    (atOld : OldLocal V ps (branchClass τ))
    (marked : p (branchClass τ) = 1 ∧ q (branchClass τ) = 1) :
    ∀ i, BSeedTest V z (branchLift τ h i) false false ∧
      readBit (p (branchLift τ h i).val) = false ∧ readBit (q (branchLift τ h i).val) = false := by
  intro i
  cases i
  · refine ⟨?_,by simp [branchLift],by simp [branchLift]⟩
    intro p _
    simp [branchLift]
  · simpa [BSeedTest,branchLift,marked.1,marked.2] using atOld

/-- Extract the marked unit bit of the old branch from the marked
component of the actual ramified torsion point. -/
lemma branch_marked {τ : ℤ} (ρ : Class .B →* SplitCoord)
    (first : (ρ (rat .B 797)).1.2 = 1) (second : (ρ (rat .B 1181)).1.2 = 1)
    (actual : ρ (branchClass τ * (rat .B 797 * rat .B 1181)) = branchCoord) :
    (ρ (branchClass τ)).1.2 = 1 := by
  rw [map_mul,map_mul] at actual
  have h := congrArg (fun c : SplitCoord => c.1.2) actual
  change (ρ (branchClass τ)).1.2 * ((ρ (rat .B 797)).1.2 * (ρ (rat .B 1181)).1.2) = 1 at h
  simpa [first,second] using h

lemma archive_diagonal :
    (FirstPair.chi (FirstPair.P₀.map FirstPair.mateP)⁻¹ ^^
      FirstPair.chi (FirstPair.P₀.map FirstPair.unitP / FirstPair.P₀.map FirstPair.mateP)) = false ∧
    (FirstPair.chi (FirstPair.Q₀.map FirstPair.mateQ)⁻¹ ^^
      FirstPair.chi (FirstPair.Q₀.map FirstPair.adjustedQ / FirstPair.Q₀.map FirstPair.mateQ)) = false := by
  rw [FirstPair.gamma_units.1,FirstPair.gamma_units.2.2.1,FirstPair.L_units.1,FirstPair.L_units.2.2.1]
  decide

#print axioms archive_jBase
#print axioms archive_bBase
#print axioms branchLift_injective
end
end Seven.Tower.Uniform
