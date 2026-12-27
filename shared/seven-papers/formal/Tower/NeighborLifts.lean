import Tower.NeighborColumns
import Tower.DualTransfer

namespace Seven.Tower.Dual
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Mumford
open Seven.Tower.Detection Seven.Tower.Pairing
noncomputable section

def run (s : PairSeed) : Run :=
  { (match s with
    | .minus79 => Archive.B1
    | .common85121 => Archive.B2
    | .positive85121 => Archive.B3
    | .positive3617 => Archive.B4) with side := .B }

lemma run_mem (s : PairSeed) : run s ∈ allRuns := by
  cases s
  · exact List.getElem_mem (l:=allRuns) (n:=10) (by decide)
  · exact List.getElem_mem (l:=allRuns) (n:=11) (by decide)
  · exact List.getElem_mem (l:=allRuns) (n:=12) (by decide)
  · exact List.getElem_mem (l:=allRuns) (n:=13) (by decide)

lemma run_twist (s : PairSeed) : ((run s).twist : ℚ) = s.twist := by
  cases s <;> norm_num [run,PairSeed.twist,Archive.B1,Archive.B2,Archive.B3,Archive.B4]

lemma columns (s : PairSeed) :
    Detection.Column (run s) (label s.left) ∧ Detection.Column (run s) (label s.right) := by
  cases s
  · exact ⟨B1_P2,B1_P4⟩
  · exact ⟨B2_P1,B2_P3⟩
  · exact ⟨B3_P1,B3_P2⟩
  · exact ⟨B4_P1,B4_P2⟩

lemma old_eq (u v : Bool) (h : (u || v) = true) :
    Norm.oldB u v = run (initial u v) := by
  cases u <;> cases v <;> first | rfl | contradiction

variable {B : Type} [AddCommGroup B] {r : ℕ} (N : RationalExact B r)
  {s : PairSeed} (D : DescentMaps N.loc N.δ (run s))

def marked (N : RationalExact B r) (e : N.H ≃+ Additive (Sq F)) (P : MumfordPair) (x : B) : Prop :=
  (2:ℕ) • x = 0 ∧ inc N x = N.δ (e.symm (Additive.ofMul (cl (label P))))

theorem lift_marked (e : N.H ≃+ Additive (Sq F))
    (natural : ∀ z, (e z).toMul = toClass D z) (P : MumfordPair)
    (hp : Detection.Column (run s) (label P)) : ∃ x, marked N e P x := by
  obtain ⟨z,hz⟩ := lift_column (run_mem s) D hp
  have he : z.val = e.symm (Additive.ofMul (cl (label P))) :=
    e.toEquiv.eq_symm_apply.mpr (congrArg Additive.ofMul ((natural z.val).trans hz))
  refine ⟨(N.proj z).val,(N.proj z).property,?_⟩
  rw [← he]
  change (N.identify.symm (N.identify (LocalGlobal.restrict N.loc N.δ N.range2 z).val)).val = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem both (e : N.H ≃+ Additive (Sq F)) (natural : ∀ z, (e z).toMul = toClass D z) :
    ∃ x y, marked N e s.left x ∧ marked N e s.right y := by
  obtain ⟨x,hx⟩ := lift_marked N D e natural _ (columns s).1
  obtain ⟨y,hy⟩ := lift_marked N D e natural _ (columns s).2
  exact ⟨x,y,hx,hy⟩

end
#print axioms run_twist
#print axioms both
end Seven.Tower.Dual
