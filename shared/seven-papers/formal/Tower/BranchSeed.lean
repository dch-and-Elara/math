import Tower.PacketBridge

namespace Seven.Tower.PacketBridge
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Seven.Tower.Packets
open Seven.Tower.LocalGlobal Seven.Tower.Primes
noncomputable section

lemma branch_word (D : Data) (g : Index 1 → O .B) :
    br (family D firstSelection) g (fun _ => true) (fun _ => false) =
      rat .B 797 * rat .B 1181 := by
  simp only [br,wordAt,pair_prod,Fin.prod_univ_one,firstFamily]
  simp [useBit]

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {B : SignAction.FieldInputs N} (F : PrimeFamily B)
    {C : Type} [AddCommGroup C] {r : ℕ} {u v : Bool} (R : RationalExact C r)
    {V : (p : ℕ) → Subgroup (Fibre .B p)} {z : Bool → Class .B}
    (A : BGeometry (u:=u) (v:=v) (locB:=R.loc) (δB:=R.δ)
      F.D firstSelection (twist F.D first u v))
    (ℓP ℓQ : Class .B →* Sign)
    (P : BPacket F.D firstSelection A V z
      (fun y => readBit (ℓP y.val)) (fun y => readBit (ℓQ y.val)))

include P in
lemma rational_eq : ∀ p, p = 0 ∨ p ∈ oldPlaces u v →
    localize .B p (rat .B 1181) = localize .B p (rat .B 797) := by
  intro p hp
  have h : family F.D firstSelection (0,true) = 1181 := firstFamily F.D true
  rw [← h]
  exact P.rational p hp (0,true)

include P in
theorem marked_eq
    (pt : ∃ w, (A.rootKernel (R.i w)).val.2 =
      cl (-((twist F.D first u v : ℤ) : K .B) * Global.theta .B)) :
    ℓP (branchClass (baseTwist u v)) = 1 ∧ ℓQ (branchClass (baseTwist u v)) = 1 := by
  obtain ⟨w,hw⟩ := pt
  let y : Old .B (oldPlaces u v) := ⟨_,branch_oldPlaces u v⟩
  have tr : twist F.D first u v = baseTwist u v * 941257 := by
    rw [(first_twist F u v).2]
    cases u <;> cases v <;> decide +kernel
  have he : cl (-((twist F.D first u v : ℤ) : K .B) * Global.theta .B) =
      branchClass (baseTwist u v) * (rat .B 797 * rat .B 1181) := by
    rw [tr,show Global.theta .B = (thetaB : K .B) by decide +kernel]
    exact pair_branch_value (by cases u <;> cases v <;> decide)
  have hw' := hw.trans he
  have h0 : R.δ (R.i w) = 0 :=
    AddMonoidHom.mem_ker.mp (by rw [← R.ex]; exact ⟨w,rfl⟩)
  have b := F.old_batch firstSelection (oldPlaces_bound u v)
  have good : NewLocal A.newLoc A.newImage
      (y.val * br (family F.D firstSelection) P.gen (fun _ => true) (fun _ => false)) := by
    rw [branch_word]
    intro i
    have h := (A.compareNew i (b.prime i) (R.i w)).mp (by rw [h0,map_zero])
    rw [hw'] at h
    exact h
  have bit := ((b_new A b P.split (valid_oldPlaces u v) P.chart F.D P.cross
    (fun t _ => P.normBit t) (fun t c => if c then readBit (ℓQ t.val) else readBit (ℓP t.val))
    P.norm P.mark y (fun _ => true) (fun _ => false)).mp good).2
  have h (c : Bool) := bit (0,c)
  constructor
  · simpa [incoming,readBit,y] using h false
  · simpa [incoming,readBit,y] using h true

end
#print axioms marked_eq
end Seven.Tower.PacketBridge
