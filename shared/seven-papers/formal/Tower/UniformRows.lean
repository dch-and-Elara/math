import Tower.UniformProduct

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes
noncomputable section

abbrev Coord := Sign × Sign

def coord (v u : Bool) : Coord := (tok v, tok u)

@[simp] lemma coord_mul (v u w t : Bool) :
    coord v u * coord w t = coord (v ^^ w) (u ^^ t) := by
  simp [coord, Prod.mk_mul_mk]

@[simp] lemma coord_eq (v u w t : Bool) :
    coord v u = coord w t ↔ v = w ∧ u = t := by
  simp [coord, tok_inj.eq_iff]

@[simp] lemma coord_bit (v u b : Bool) :
    useBit (coord v u) b = coord (b && v) (b && u) := by
  cases b <;> rfl

lemma coord_read (x : Coord) : coord (readBit x.1) (readBit x.2) = x := by
  cases x
  simp [coord]

abbrev SplitCoord := Coord × Coord

def branchCoord : SplitCoord := (coord true false, coord true true)
def traceCoord (l : Bool) : SplitCoord := (coord true l, coord false l)

def spanCoord (l : Bool) (b : Column) : SplitCoord :=
  useBit branchCoord b.1 * useBit (traceCoord l) b.2

lemma span_formula (l e x : Bool) :
    spanCoord l (e,x) = (coord (e ^^ x) (x && l), coord e (e ^^ (x && l))) := by
  simp [spanCoord, branchCoord, traceCoord, useBit, coord, Prod.mk_mul_mk]
  cases e <;> cases x <;> cases l <;> decide

lemma span_injective (l : Bool) : Function.Injective (spanCoord l) := by
  rintro ⟨e,x⟩ ⟨f,y⟩ h
  rw [span_formula, span_formula, Prod.mk.injEq, coord_eq, coord_eq] at h
  obtain ⟨⟨he,_⟩,hf,_⟩ := h
  subst f
  exact Prod.ext rfl (Bool.xor_right_inj.mp he)

theorem split_image (U : Subgroup SplitCoord) (l : Bool)
    (bound : Nat.card U ≤ 4) (W : branchCoord ∈ U) (L : traceCoord l ∈ U) (z : SplitCoord) :
    z ∈ U ↔ ∃ b : Column, spanCoord l b = z := by
  have mem (b : Column) : spanCoord l b ∈ U := by
    apply U.mul_mem
    · cases b.1
      · exact U.one_mem
      · exact W
    · cases b.2
      · exact U.one_mem
      · exact L
  let f (b : Column) : U := ⟨spanCoord l b, mem b⟩
  have inj : Function.Injective f := fun _ _ h => span_injective l (congrArg Subtype.val h)
  have card : Nat.card Column = 4 := by simp [Column,Nat.card_eq_fintype_card]
  have le := Nat.card_le_card_of_injective f inj
  have eq : Nat.card Column = Nat.card U := le_antisymm le (bound.trans_eq card.symm)
  have onto := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2
  exact ⟨fun h => by
    obtain ⟨b,hb⟩ := onto ⟨z,h⟩
    exact ⟨b,congrArg Subtype.val hb⟩,
    fun ⟨b,h⟩ => h ▸ mem b⟩

theorem split_membership (U : Subgroup SplitCoord) (l : Bool)
    (bound : Nat.card U ≤ 4) (W : branchCoord ∈ U) (L : traceCoord l ∈ U)
    (e x u t : Bool) :
    (coord (e ^^ x) u, coord e t) ∈ U ↔ (u,t) = (x && l, e ^^ (x && l)) := by
  rw [split_image U l bound W L]
  constructor
  · rintro ⟨⟨f,y⟩,h⟩
    rw [span_formula,Prod.mk.injEq,coord_eq,coord_eq] at h
    obtain ⟨⟨hv,hu⟩,he,ht⟩ := h
    subst f
    rw [Bool.xor_right_inj] at hv
    subst y
    exact Prod.ext hu.symm ht.symm
  · rintro ⟨⟩
    exact ⟨(e,x),span_formula l e x⟩

theorem inert_membership (U : Subgroup Coord) (bound : Nat.card U ≤ 2)
    (W : coord true false ∈ U) (e u : Bool) :
    coord e u ∈ U ↔ u = false := by
  have hm (b : Bool) : coord b false ∈ U := by
    cases b
    · exact U.one_mem
    · exact W
  let f (b : Bool) : U := ⟨coord b false,hm b⟩
  have inj : Function.Injective f := fun _ _ h => ((coord_eq _ _ _ _).mp (congrArg Subtype.val h)).1
  have card : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have le := Nat.card_le_card_of_injective f inj
  have eq : Nat.card Bool = Nat.card U := le_antisymm le (bound.trans_eq card.symm)
  have onto := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2
  constructor
  · intro h
    obtain ⟨b,hb⟩ := onto ⟨coord e u,h⟩
    exact ((coord_eq _ _ _ _).mp (congrArg Subtype.val hb)).2.symm
  · rintro rfl
    exact hm e

/-! The input maps are the two components of localization, using the same
rational uniformizer in both unramified completions. -/

variable {ps : List ℕ} {n : ℕ} {v : Index n → ℕ} {g : Index n → O .B}

structure BCoordinates (s : ∀ i, Split (v i) (g i)) (i : Index n) where
  unit : Bool → Class .B →* Sign
  normUnit : Class .B →* Sign
  norm_rule : ∀ z, unit false z * unit true z = normUnit z
  rat_unit : ∀ j, ∀ c, unit c (rat .B (v j)) = 1
  norm_gen : ∀ j, normUnit (image (g j)) = 1

namespace BCoordinates
variable {s : ∀ i, Split (v i) (g i)} {i : Index n} (C : BCoordinates s i)

def map : Class .B →* SplitCoord :=
  ((ordChar (s i).left).prod (C.unit false)).prod
    ((ordChar (s i).right).prod (C.unit true))

lemma agree (j : Index n) : C.unit true (image (g j)) = C.unit false (image (g j)) := by
  apply mul_left_cancel (a := C.unit false (image (g j)))
  rw [C.norm_rule,C.norm_gen,← map_mul,sq_id,map_one]

lemma candidate (hs : Valid ps) (b : Batch ps v) (D : Data) (y : Old .B ps) (e x : Bits n)
    (cross : ∀ j, j ≠ i → C.unit false (image (g j)) = tok (D.edge (v j) (v i))) :
    C.map (y.val * br v g e x) =
      let u := readBit (C.unit false y.val)
      let w := readBit (C.unit true y.val)
      let a := readBit (C.unit false (image (g i)))
      let t := readBit (incoming D v i x)
      (coord (e i ^^ x i) ((u ^^ (x i && a)) ^^ t),
       coord (e i) ((w ^^ (x i && a)) ^^ t)) := by
  have hu : Unramified (v i) y.val :=
    (good_tests hs _).mp y.property _ (b.prime i) (b.fresh i)
  have hv := (s i).test y.val |>.mp hu
  have hb := br_bits b s e x i
  have units (c : Bool) :
      C.unit c (y.val * br v g e x) =
        C.unit c y.val * (useBit (C.unit false (image (g i))) (x i) * incoming D v i x) := by
    unfold br
    rw [map_mul,map_mul,word_null (C.unit c) (fun j => C.rat_unit j c),one_mul]
    cases c
    · rw [see_new D _ _ _ _ _ cross]
    · rw [see_new D _ _ _ _ _ (fun j h => (C.agree j).trans (cross j h)),C.agree]
  have bit : useBit (C.unit false (image (g i))) (x i) =
      tok (x i && readBit (C.unit false (image (g i)))) := by rw [← read_use,tok_read]
  simp only [map,coord,MonoidHom.prod_apply,ord_apply,units,tok_xor,tok_read,bit]
  rw [vbit_mul (s i).left,vbit_mul (s i).right,hv.1,hv.2,hb.1,hb.2,
    Bool.false_xor,Bool.false_xor,tok_xor,mul_assoc,mul_assoc]

theorem two_rows (hs : Valid ps) (b : Batch ps v) (D : Data) (y : Old .B ps) (e x : Bits n)
    (cross : ∀ j, j ≠ i → C.unit false (image (g j)) = tok (D.edge (v j) (v i)))
    (U : Subgroup SplitCoord) (l : Bool)
    (bound : Nat.card U ≤ 4) (W : branchCoord ∈ U) (L : traceCoord l ∈ U) :
    C.map (y.val * br v g e x) ∈ U ↔
      e i = readBit (C.normUnit y.val) ∧
      (readBit (C.unit false y.val) ^^
        (x i && (readBit (C.unit false (image (g i))) ^^ l)) ^^
        readBit (incoming D v i x)) = false := by
  rw [C.candidate hs b D y e x cross,split_membership U l bound W L]
  change rowTest _ _ _ _ _ _ _ ↔ _
  rw [two_local_rows,← read_mul,C.norm_rule]

end BCoordinates

#print axioms split_image
#print axioms BCoordinates.two_rows
end
end Seven.Tower.Uniform
