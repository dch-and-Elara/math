import Tower.UniformCounts

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
open Seven.Tower.LocalGlobal Seven.Tower.SignAction NumberField
noncomputable section

abbrev BaseOld := Old .B (oldPlaces false false)

def correctionInt : O .B := FirstPair.y

lemma correction_unit : IsUnit correctionInt := by
  apply IsUnit.of_mul_eq_one ((-FirstPair.s-2 : FirstPair.O) : O .B)
  change FirstPair.y * (-FirstPair.s-2) = 1
  unfold FirstPair.y
  linear_combination -FirstPair.s_sq

def correction : BaseOld :=
  ⟨image correctionInt,supported_of_mem (valid_oldPlaces false false)
    (unit_mem _ correction_unit)⟩

def seedClass (c : Bool) : Class .B := image (a := .B) (initial c)

private lemma picked_false :
    pick (classes B5) (FirstPair.correctionSelection false) =
      cl (FirstPair.col 0) * (cl (FirstPair.col 1) * cl (FirstPair.col 12)) := by
  simp only [classes,input,B5,FirstPair.correctionSelection,List.replicate_succ,
    List.replicate_zero,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    pick, Bool.false_eq_true, ite_true, ite_false, Bool.not_false, one_mul,mul_one]
  rfl

private lemma picked_true :
    pick (classes B5) (FirstPair.correctionSelection true) =
      cl (FirstPair.col 0) * (cl (FirstPair.col 1) * cl (FirstPair.col 14)) := by
  simp only [classes,input,B5,FirstPair.correctionSelection,List.replicate_succ,
    List.replicate_zero,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    pick, Bool.false_eq_true, ite_true, ite_false, Bool.not_true, one_mul,mul_one]
  rfl

lemma picked_correction (c : Bool) :
    pick (classes B5) (FirstPair.correctionSelection c) = correction.val * seedClass c := by
  have hn : (correctionInt : K .B) ≠ 0 :=
    fun e => correction_unit.ne_zero (RingOfIntegers.ext e)
  have minus : cl (-1 : K .B) * cl (-(correctionInt : K .B)) = cl (correctionInt : K .B) := by
    rw [← cl_mul (by norm_num) (neg_ne_zero.mpr hn),neg_mul_neg,one_mul]
  have h0 := FirstPair.columns.1
  have h1 := FirstPair.columns.2.1
  cases c
  · rw [picked_false,← mul_assoc,h0,h1,FirstPair.columns.2.2.1]
    exact congrArg (· * cl (FirstPair.gammaP : FirstPair.K)) minus
  · rw [picked_true,← mul_assoc,h0,h1,FirstPair.columns.2.2.2.2.1]
    exact congrArg (· * cl (FirstPair.gammaQ : FirstPair.K)) minus

section
variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)]
  {loc : ∀ l, G →+ L l} {δ : H →+ G}

lemma archived_correction (A : DescentMaps loc δ B5) (c : Bool) :
    OldLocal A.kummer (oldPlaces false false) (correction.val * seedClass c) := by
  intro p hp
  have mem : p ∈ FirstPair.oldRows.map LocalRow.place := by
    rw [FirstPair.old_places.1]
    exact List.mem_cons.mpr hp
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
  have hr' : row ∈ B5.localRows :=
    FirstPair.old_places.2.symm ▸ List.mem_append_left _ hr
  have run : B5 ∈ allRuns := first_mem .B false false
  obtain ⟨d⟩ := archived_rows run row hr'
  let v : PlaceQ := ⟨_,position run hr'⟩
  rw [← picked_correction c]
  apply (d.local_test _ (A.finite v (listed_place run hr')) (local_points run A hr') _ _).mpr
  · exact FirstPair.old_tests _ hr c
  · rw [rows_dim run hr']
    exact A.bound v (listed_place run hr')

def archived_base (A : DescentMaps loc δ B0) :
    selmer loc δ ≃ {y : BaseOld // OldLocal A.kummer (oldPlaces false false) y.val} where
  toFun x := by
    obtain ⟨h,tests⟩ := (all_local (by simp [allRuns]) A x.val).mp x.property
    refine ⟨⟨toClass A x.val,h⟩,fun p hp => ?_⟩
    obtain ⟨row,hr,rfl⟩ := (place_rows (r := B0) (by simp [allRuns]) p).mpr hp
    exact tests row hr
  invFun y := by
    let x := (toClass A).symm y.val.val
    refine ⟨x,(all_local (by simp [allRuns]) A x).mpr ?_⟩
    change Supported (placesOf B0) (toClass A ((toClass A).symm y.val.val)) ∧ _
    have he := (toClass A).apply_symm_apply y.val.val
    simp only [x,he]
    exact ⟨y.val.property, fun row h => y.property row.place
      ((place_rows (r := B0) (by simp [allRuns]) row.place).mp ⟨row,h,rfl⟩)⟩
  left_inv x := Subtype.ext ((toClass A).symm_apply_apply x.val)
  right_inv y := Subtype.ext (Subtype.ext ((toClass A).apply_symm_apply y.val.val))

lemma archived_base_order (A : DescentMaps loc δ B0) :
    Nat.card {y : BaseOld // OldLocal A.kummer (oldPlaces false false) y.val} = 2 := by
  rw [← Nat.card_congr (archived_base A),selmer_card (by simp [allRuns]) A]
  rfl

lemma base_branch (A : DescentMaps loc δ B0) :
    OldLocal A.kummer (oldPlaces false false) (branchClass 1) := by
  have hθ : Global.theta .B = (thetaB : K .B) := by decide +kernel
  have hd : B0.twist = 1 := rfl
  refine archivedImage_branch (r := B0) (a := .B) A rfl (valid_oldPlaces false false)
    (extra := 1) ?_ ?_ ?_
  · rw [hd]
    exact mul_ne_zero (by norm_num) (theta_ne_zero .B)
  · rw [hd,mul_one,hθ]
    exact rfl
  · intro p _
    exact map_one _

def archived_branch_pair (A : DescentMaps loc δ B0) :
    Bool ≃ {y : BaseOld // OldLocal A.kummer (oldPlaces false false) y.val} := by
  let f (c : Bool) : {y : BaseOld // OldLocal A.kummer (oldPlaces false false) y.val} :=
    ⟨branchW false false c,by
      cases c
      · intro p _
        change localize .B p 1 ∈ A.kummer p
        rw [map_one]
        exact (A.kummer p).one_mem
      · exact base_branch A⟩
  have h := archived_base_order A
  have : Finite {y : BaseOld // OldLocal A.kummer (oldPlaces false false) y.val} :=
    (Nat.card_pos_iff.mp (h.symm ▸ (by decide : 0 < 2))).2
  exact Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ e => branchW_injective false false (congrArg Subtype.val e),
      by rw [h,Nat.card_eq_fintype_card]; rfl⟩)

lemma archived_branch_span (A : DescentMaps loc δ B0) (χ : Class .B →* Sign)
    (branch : χ (branchClass 1) = 1) (y : BaseOld)
    (test : OldLocal A.kummer (oldPlaces false false) y.val) : χ y.val = 1 := by
  obtain ⟨b,hb⟩ := (archived_branch_pair A).surjective ⟨y,test⟩
  have e : (branchW false false b).val = y.val := congrArg (fun z => z.val.val) hb
  rw [← e]
  cases b
  · exact map_one _
  · exact branch

end

#print axioms archived_correction
#print axioms archived_branch_pair
#print axioms archived_branch_span
end
end Seven.Tower.Uniform
