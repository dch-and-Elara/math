import Tower.NormOldTransport

namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def BranchEvaluation85121 {L : Local} (K : SeedKummer (p := 85121) L) (t : ℤ) : Prop :=
  Additive.ofMul (localize .J 85121 (cl
    (-(((Archive.J2.twist : ℤ) : Global.K .J) * (t : Global.K .J))*Global.theta .J))) ∈ K.l.range

/-- The ramified right-hand row at 85121 consists of the branch point.
Transport its evaluation in the quartic algebra even when the multiplying
unit fails to be a square in the rational completion. -/
theorem second_at85121_from_branch (L : Local) (K : SeedKummer (p := 85121) L)
    (t : ℤ) (unit : ¬ (85121 : ℤ) ∣ t)
    (left : secondAt85121.left.Geometry K.k)
    (index : (twice L.B).range.index = 2)
    (branch : BranchEvaluation85121 K t) :
    L.Tested (bRam true) := by
  let d := secondAt85121.decoder
  let c := OddArchive.J2_6
  let f : OddFrame .J 85121 OddArchive.Jp85121.factors := oddFrameOf (by decide +kernel)
  have hc : c ∈ OddArchive.rows := by
    simp only [c,OddArchive.rows,List.mem_cons,eq_self,true_or,or_true]
  have values : ArchiveValues Archive.J2 [.branch] d (bRam true).right :=
    odd_values_checked c hc rfl f
  have nt : ((Archive.J2.twist : ℤ) : Global.K .J) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (by decide)
  have eval : Additive.ofMul (atPlace .J 85121
      (Witness.branch.representativeCoeffs Archive.J2.twist Side.J.theta)) ∈ K.l.range := by
    unfold atPlace
    simp only [Witness.eval_representativeCoeffs,Witness.squareclassRepresentative]
    exact branch_at85121_unit _ nt t unit ▸ branch
  have hright : RowPoints d K.l (bRam true).right := by
    refine ⟨values.width,?_,by rw [index]; decide,by rw [index]; decide +kernel⟩
    intro n hn
    have h : d.read n ∈ (bRam true).right.map d.read := List.mem_map.mpr ⟨n,hn,rfl⟩
    rw [← values.values] at h
    have h' := List.mem_singleton.mp h
    rw [h']
    exact eval
  apply L.tested_of_coordinates _ K.geometry d (squareclasses_two _ _) K.k K.l _
    (secondAt85121.left.points K.k left) hright
  exact fun x y => (K.classes x y).trans
    (K.geometry.coincide_of_halves x y _ _ (K.ha x) (K.hb y)).symm

namespace Step
attribute [local instance] Primes.Data.normNumberField
variable {D : Primes.Data} {V A B U : Type} [Fintype V]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]

/-- The outer step with a multiplying unit at 85121. At this prime
the only required point evaluation is the actual branch class. -/
theorem second_from_transported (S : Step D 1 V A B U) (t : ℤ) (unit : ¬ (85121 : ℤ) ∣ t)
    (left : ∀ w, finitePlace (show Nat.Prime 19 by decide) w ∈ S.support.finite)
    (right : ∀ w, finitePlace (show Nat.Prime 85121 by norm_num) w ∈ S.support.finite)
    (at19 : ∀ v, S.over v 19 → secondAt19.Applicable (S.places v))
    (at85121 : ∀ v, S.over v 85121 → ∃ K : SeedKummer (p := 85121) (S.places v),
      secondAt85121.left.Geometry K.k ∧ (Norm.twice (S.places v).B).range.index = 2 ∧
        BranchEvaluation85121 K t)
    (other : ∀ v, ¬ S.over v 19 → ¬ S.over v 85121 → (S.places v).Outside ∨
      (S.over v 2 ∧ secondDyadic.Applicable (S.places v)) ∨
      (S.over v 11 ∧ secondAt11.Applicable (S.places v))) : S.Second := by
  refine S.second_of_places left right ?_
    (fun v hv => secondAt19.of_applicable _ (at19 v hv)) ?_
  · intro v hn hn'
    rcases other v hn hn' with h | ⟨hv,hl⟩ | ⟨hv,hl⟩
    · exact .inl h
    · exact .inr ⟨1,.inl rfl,hv,secondDyadic.of_applicable _ hl⟩
    · exact .inr ⟨2,.inr rfl,hv,secondAt11.of_applicable _ hl⟩
  · intro v hv
    obtain ⟨K,hl,hi,hb⟩ := at85121 v hv
    exact second_at85121_from_branch _ K t unit hl hi hb

end Step

end
#print axioms second_at85121_from_branch
#print axioms Step.second_from_transported
end Seven.Tower.Norm
