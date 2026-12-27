import Tower.UniformGlobal

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Packets
open Seven.Tower.LocalGlobal
noncomputable section

variable {n : ℕ} {ps : List ℕ} {v : Index n → ℕ}
variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ q, AddCommGroup (L q)]
    {loc : ∀ q, G →+ L q} {δ : H →+ G} {d : ℤ}

def JSeedTest (V : (p : ℕ) → Subgroup (Fibre .J p)) (η : Old .J ps → Bool)
    (y : Old .J ps) (u : Bool) : Prop :=
  η y = false ∧ OldLocal V ps (y.val * useBit (rat .J 797) u)

def BSeedTest (V : (p : ℕ) → Subgroup (Fibre .B p)) (z : Bool → Class .B)
    (y : Old .B ps) (u w : Bool) : Prop :=
  OldLocal V ps (y.val * useBit (z false) u * useBit (z true) w)

def JFlat (good : Old .J ps → Bool → Prop) (n : ℕ) :=
  {z : Old .J ps × Bits n // good z.1 (full z.2)}

def BFlat (old : Old .B ps → Bool → Bool → Prop) (p q : Old .B ps → Bool) (n : ℕ) :=
  {z : Old .B ps × Bits n //
    old z.1 (total z.2 false) (total z.2 true) ∧ rows (p z.1) (q z.1) false (List.ofFn (cols z.2))}

def jRows (good : Old .J ps → Bool → Prop) (m : ℕ) : JFlat good (m+1) ≃ JRows good m :=
  ((Equiv.refl _).prodCongr (bitHead m)).subtypeEquiv fun ⟨_,x⟩ => by
    exact iff_of_eq (congrArg _ (head_full x))

def bRows (old : Old .B ps → Bool → Bool → Prop) (p q : Old .B ps → Bool) (m : ℕ) :
    BFlat old p q (m+1) ≃ BRows old p q m where
  toFun z := ⟨(z.val.1,(bitList (m+1) z.val.2).val),List.length_ofFn,
    by
      change old z.val.1 (parity Prod.fst (List.ofFn (cols z.val.2)))
        (parity Prod.snd (List.ofFn (cols z.val.2))) ∧
        rows (p z.val.1) (q z.val.1) false (List.ofFn (cols z.val.2))
      simpa only [fst_parity,snd_parity] using z.property⟩
  invFun z := by
    let x := (bitList (m+1)).symm ⟨z.val.2,z.property.1⟩
    have hx : List.ofFn (cols x) = z.val.2 :=
      congrArg Subtype.val ((bitList (m+1)).apply_symm_apply ⟨z.val.2,z.property.1⟩)
    refine ⟨(z.val.1,x),?_⟩
    rw [← fst_parity,← snd_parity,hx]
    exact z.property.2
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl ((bitList (m+1)).symm_apply_apply z.val.2)
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val ((bitList (m+1)).apply_symm_apply
      ⟨z.val.2,z.property.1⟩))

section Original

variable (A : UniformDescent (ps := ps) .J d v (fun _ => Coord) loc δ)
variable (hs : Valid ps) (b : Batch ps v) (inert : ∀ i, Prime (v i : O .J))

structure JChart (A : UniformDescent (ps := ps) .J d v (fun _ => Coord) loc δ)
    (inert : ∀ i, Prime (v i : O .J)) where
  unit : Index n → Class .J →* Sign
  localize : ∀ i, A.newLoc i = (ordChar (inert i)).prod (unit i)
  bound : ∀ i, Nat.card (A.newImage i) ≤ 2
  branch : ∀ i, coord true false ∈ A.newImage i
  rational : ∀ i j, unit i (rat .J (v j)) = 1

include hs b in
theorem j_new (C : JChart A inert) (η : Old .J ps → Bool)
    (agree : ∀ i y, readBit (C.unit i y.val) = η y)
    (a : Old .J ps) (x : Bits n) (i : Index n) :
    A.newLoc i (a.val * jr v x) ∈ A.newImage i ↔ η a = false := by
  have hv := (unram.mp ((good_tests hs _).mp a.property _ (b.prime i) (b.fresh i)))
    _ (inert i) (dvd_refl _)
  have he : vbit (v i : O .J) (jr v x) = x i := by
    unfold jr rat
    rw [hit b (i:=i) (inert i) (dvd_refl _) (fun j => v j) (fun _ => dvd_refl _),
      vbit_self (inert i), Bool.and_true]
  rw [C.localize,MonoidHom.prod_apply,ord_apply,vbit_mul (inert i),hv,he,Bool.false_xor]
  rw [map_mul,jr,word_null (C.unit i) (C.rational i),mul_one]
  rw [← tok_read (C.unit i a.val)]
  change coord (x i) (readBit (C.unit i a.val)) ∈ A.newImage i ↔ η a = false
  rw [inert_membership _ (C.bound i) (C.branch i),agree]

def jFlat (C : JChart A inert) (i₀ : Index n)
    (away : ∀ p, p.Prime → p ∉ ps → (∀ i, p ≠ v i) → ¬p ∣ 2*3*11*71*d.natAbs)
    (V : (p : ℕ) → Subgroup (Fibre .J p)) (η : Old .J ps → Bool)
    (agree : ∀ i y, readBit (C.unit i y.val) = η y)
    (same : ∀ p, p = 0 ∨ p ∈ ps → A.oldImage p = V p)
    (rat_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .J p (rat .J (v i)) = localize .J p (rat .J 797)) :
    selmer loc δ ≃ JFlat (JSeedTest V η) n := by
  apply (A.solutions hs b away (jSpace hs b inert)).trans
  apply Equiv.subtypeEquivRight
  rintro ⟨y,x⟩
  change OldLocal A.oldImage ps (y.val * jr v x) ∧ NewLocal A.newLoc A.newImage (y.val * jr v x) ↔ _
  rw [old_J _ _ same rat_same]
  unfold NewLocal
  simp only [j_new A hs b inert C η agree]
  exact ⟨fun h => ⟨h.2 i₀,h.1⟩,fun h => ⟨h.2,fun _ => h.1⟩⟩

end Original

section Neighbour

variable {g : Index n → O .B}
variable (A : UniformDescent (ps := ps) .B d v (fun _ => SplitCoord) loc δ)
variable (b : Batch ps v) (s : ∀ i, Split (v i) (g i))

structure BChart (A : UniformDescent (ps := ps) .B d v (fun _ => SplitCoord) loc δ)
    (s : ∀ i, Split (v i) (g i)) where
  coords : ∀ i, BCoordinates s i
  localize : ∀ i, A.newLoc i = (coords i).map
  l : Index n → Bool
  bound : ∀ i, Nat.card (A.newImage i) ≤ 4
  branch : ∀ i, branchCoord ∈ A.newImage i
  trace : ∀ i, traceCoord (l i) ∈ A.newImage i

def BChart.diag (C : BChart A s) (i : Index n) : Bool :=
  readBit ((C.coords i).unit false (image (g i))) ^^ C.l i

include b in
lemma b_new (hs : Valid ps) (C : BChart A s) (D : Data)
    (cross : ∀ i j, j ≠ i → (C.coords i).unit false (image (g j)) = tok (D.edge (v j) (v i)))
    (normBit markBit : Old .B ps → Bool → Bool)
    (norm : ∀ i y, readBit ((C.coords i).normUnit y.val) = normBit y i.2)
    (mark : ∀ i y, readBit ((C.coords i).unit false y.val) = markBit y i.2)
    (y : Old .B ps) (e x : Bits n) :
    NewLocal A.newLoc A.newImage (y.val * br v g e x) ↔
      e = (fun i => normBit y i.2) ∧
      ∀ i, (markBit y i.2 ^^ (x i && C.diag A s i) ^^ readBit (incoming D v i x)) = false := by
  unfold NewLocal
  rw [funext_iff,← forall_and]
  apply forall_congr'
  intro i
  rw [C.localize,(C.coords i).two_rows hs b D y e x (cross i) _
    (C.l i) (C.bound i) (C.branch i) (C.trace i),norm,mark]
  rfl

def eliminateExponents (norm : Old .B ps → Bool)
    (P : Old .B ps → Bits n → Bits n → Prop) (Q : Old .B ps → Bits n → Prop)
    (h : ∀ y e x, P y e x ↔ e = (fun _ => norm y) ∧ Q y x) :
    {z : Old .B ps × Bits n × Bits n // P z.1 z.2.1 z.2.2} ≃
      {z : Old .B ps × Bits n // Q z.1 z.2} where
  toFun z := ⟨(z.val.1,z.val.2.2),((h _ _ _).mp z.property).2⟩
  invFun z := ⟨(z.val.1,fun _ => norm z.val.1,z.val.2),(h _ _ _).mpr ⟨rfl,z.property⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Prod.ext ((h _ _ _).mp z.property).1.symm rfl))
  right_inv _ := rfl

def bFlat (hs : Valid ps) (C : BChart A s) (D : Data)
    (cross : ∀ i j, j ≠ i → (C.coords i).unit false (image (g j)) = tok (D.edge (v j) (v i)))
    (away : ∀ p, p.Prime → p ∉ ps → (∀ i, p ≠ v i) → ¬p ∣ 2*3*11*71*d.natAbs)
    (V : (p : ℕ) → Subgroup (Fibre .B p)) (seed : Bool → Class .B)
    (normBit : Old .B ps → Bool) (markBit : Old .B ps → Bool → Bool)
    (norm : ∀ i y, readBit ((C.coords i).normUnit y.val) = normBit y)
    (mark : ∀ i y, readBit ((C.coords i).unit false y.val) = markBit y i.2)
    (same : ∀ p, p = 0 ∨ p ∈ ps → A.oldImage p = V p)
    (rat_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .B p (rat .B (v i)) = localize .B p (rat .B 797))
    (gen_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .B p (image (g i)) = localize .B p (seed i.2)) :
    selmer loc δ ≃ {z : Old .B ps × Bits n //
      BSeedTest V seed z.1 (total z.2 false) (total z.2 true) ∧
      ∀ i, (markBit z.1 i.2 ^^ (z.2 i && C.diag A s i) ^^ readBit (incoming D v i z.2)) = false} := by
  apply (A.solutions hs b away (bSpace hs b s)).trans
  refine eliminateExponents normBit
    (fun y e x => OldLocal A.oldImage ps (y.val * br v g e x) ∧
      NewLocal A.newLoc A.newImage (y.val * br v g e x))
    (fun y x => BSeedTest V seed y (total x false) (total x true) ∧
      ∀ i, (markBit y i.2 ^^ (x i && C.diag A s i) ^^ readBit (incoming D v i x)) = false) ?_
  intro y e x
  rw [b_new A b s hs C D cross (fun y _ => normBit y) markBit norm mark]
  constructor
  · rintro ⟨h,rfl,r⟩
    exact ⟨rfl,(old_B _ _ same rat_same seed gen_same y _ x).mp h,r⟩
  · rintro ⟨rfl,h,r⟩
    exact ⟨(old_B _ _ same rat_same seed gen_same y _ x).mpr h,rfl,r⟩

end Neighbour

lemma triangular_test (D : Data) (e : Fin n ↪o ℕ) (p q : Bool) (x : Bits n) :
    (∀ i, ((if i.2 then q else p) ^^ readBit (incoming D (family D e) i x)) = false) ↔
    rows p q false (List.ofFn (cols x)) := by
  rw [← incoming_rows D e]
  apply forall_congr'
  intro i
  rw [← (tok_read (incoming D (family D e) i x))]
  generalize readBit (incoming D (family D e) i x) = r
  generalize (if i.2 then q else p) = k
  rw [tok_inj.eq_iff]
  cases k <;> cases r <;> decide

#print axioms jFlat
#print axioms bFlat
end
end Seven.Tower.Uniform
