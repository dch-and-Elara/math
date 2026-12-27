import Tower.UniformPackets
import Tower.UniformBatch

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Packets
open Seven.Tower.LocalGlobal
noncomputable section

variable {ps : List ℕ} {m : ℕ}
variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ q, AddCommGroup (L q)]
    {loc : ∀ q, G →+ L q} {δ : H →+ G} {d : ℤ}

def pairedB (D : Data) (e : Fin (m+1) ↪o ℕ)
    {g : Index (m+1) → O .B} (s : ∀ i, Split (family D e i) (g i))
    (A : UniformDescent (ps := ps) .B d (family D e) (fun _ => SplitCoord) loc δ)
    (hs : Valid ps) (b : Batch ps (family D e)) (C : BChart A s)
    (cross : ∀ i j, j ≠ i → (C.coords i).unit false (image (g j)) =
      tok (D.edge (family D e j) (family D e i)))
    (away : ∀ p, p.Prime → p ∉ ps → (∀ i, p ≠ family D e i) → ¬p ∣ 2*3*11*71*d.natAbs)
    (V : (p : ℕ) → Subgroup (Fibre .B p)) (seed : Bool → Class .B)
    (normBit p q : Old .B ps → Bool)
    (norm : ∀ i y, readBit ((C.coords i).normUnit y.val) = normBit y)
    (mark : ∀ i y, readBit ((C.coords i).unit false y.val) = if i.2 then q y else p y)
    (zero : ∀ i, C.diag A s i = false)
    (same : ∀ p, p = 0 ∨ p ∈ ps → A.oldImage p = V p)
    (rat_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .B p (rat .B (family D e i)) = localize .B p (rat .B 797))
    (gen_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .B p (image (g i)) = localize .B p (seed i.2)) :
    selmer loc δ ≃ BRows (BSeedTest V seed) p q m := by
  refine (bFlat A b s hs C D cross away V seed normBit
    (fun y c => if c then q y else p y) norm mark same rat_same gen_same).trans ?_
  refine (Equiv.subtypeEquivRight ?_).trans (bRows _ _ _ _)
  rintro ⟨y,x⟩
  change (_ ∧ ∀ i, ((_ ^^ (x i && C.diag A s i)) ^^ _) = false) ↔
    (_ ∧ rows (p y) (q y) false (List.ofFn (cols x)))
  simp only [zero,Bool.and_false,Bool.xor_false]
  exact and_congr_right fun _ => triangular_test D e (p y) (q y) x

def onePairB {Y : Type} (old : Y → Bool → Bool → Prop) (p q : Y → Bool) :
    BRows old p q 0 ≃ BBase old p q where
  toFun z := ⟨z.val.1,by
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp z.property.1
    have h := z.property.2
    rw [hc] at h
    have hr : c.2 = p z.val.1 ∧ c.1 = q z.val.1 := by simpa [rows,parity] using h.2
    simpa [parity,hr.1,hr.2] using h.1⟩
  invFun z := ⟨(z.val,[(q z.val,p z.val)]),rfl,by simpa [parity,rows] using z.property⟩
  left_inv z := by
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp z.property.1
    have h := z.property.2.2
    rw [hc] at h
    have hh : c.2 = p z.val.1 ∧ c.1 = q z.val.1 := by simpa [rows,parity] using h
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change [(q z.val.1,p z.val.1)] = z.val.2
    rw [hc,← hh.1,← hh.2,Prod.eta]
  right_inv _ := rfl

/-! The same-type calculation uses the actual two-slot local equations
before any vanishing of the diagonal. -/

def singleBits : Bits 1 ≃ Column where
  toFun x := (x (0,false),x (0,true))
  invFun c i := if i.2 then c.2 else c.1
  left_inv x := by
    funext i
    obtain ⟨i,c⟩ := i
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    cases c <;> rfl
  right_inv _ := rfl

lemma one_total (x : Bits 1) (c : Bool) : total x c = x (0,c) := by
  rw [total, Fin.prod_univ_one,read_tok]

def twoPrimes (p q : ℕ) (i : Index 1) := if i.2 then q else p

theorem twoBatch {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (fp : p ∉ ps) (fq : q ∉ ps) :
    Batch ps (twoPrimes p q) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,c⟩
    cases c <;> assumption
  · rintro ⟨i,c⟩ ⟨j,b⟩ h
    have e : i = j := Subsingleton.elim _ _
    cases c <;> cases b <;> simp_all [twoPrimes]
  · rintro ⟨_,c⟩
    cases c <;> assumption

lemma zero_incoming (D : Data) {p q : ℕ} (hp : D.good p) (hq : D.good q)
    (ne : p ≠ q) (edge : D.edge p q = false) (i : Index 1) (x : Bits 1) :
    incoming D (twoPrimes p q) i x = 1 := by
  have rev := (D.symm _ _ hp hq ne).symm.trans edge
  rw [incoming,pair_prod,Fin.prod_univ_one,Fin.prod_univ_one]
  obtain ⟨i,c⟩ := i
  have he : i = 0 := Subsingleton.elim _ _
  subst i
  cases c <;> simp [twoPrimes,edge,rev]

lemma use_xor (z : Class .B) (x y : Bool) : useBit z x * useBit z y = useBit z (x ^^ y) := by
  cases x <;> cases y <;> simp [sq_id]

def sameTypeRows (V : (p : ℕ) → Subgroup (Fibre .B p)) (z : Class .B)
    (mark : Old .B ps → Bool) (d₀ d₁ : Bool) :
    {a : Old .B ps × Bits 1 //
      BSeedTest V (fun _ => z) a.1 (total a.2 false) (total a.2 true) ∧
      ∀ i, (mark a.1 ^^ (a.2 i && (if i.2 then d₁ else d₀))) = false} ≃
    Diagonal.Rows (fun y u => OldLocal V ps (y.val * useBit z u)) mark d₀ d₁ := by
  apply ((Equiv.refl _).prodCongr singleBits).subtypeEquiv
  rintro ⟨y,x⟩
  change _ ↔ OldLocal V ps (y.val * useBit z (x (0,false) ^^ x (0,true))) ∧
    (mark y ^^ (x (0,false) && d₀)) = false ∧ (mark y ^^ (x (0,true) && d₁)) = false
  simp only [BSeedTest,one_total,mul_assoc,use_xor,Prod.forall,Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true,Bool.forall_bool,Bool.false_eq_true,ite_false,ite_true]

/-- Kummer cardinality from the exact maps, for an arbitrary finite
coordinate space for the localization kernel. -/
theorem selmer_size {T M : Type} [AddCommGroup T] [AddCommGroup M] [Finite T]
    (r : ℕ) (mw : M ≃+ (Fin r → ℤ) × T) (two : Nat.card (Two T) = 2)
    (i : M →+ H) (pt : i.ker = (nsmulAddMonoidHom (α:=M) 2).range)
    (ex : i.range = δ.ker) (h2 : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0) :
    Nat.card (selmer loc δ) = 2^(r+1) * Nat.card (Two (primary loc)) := by
  let f := restrict loc δ h2
  have ker : Nat.card f.ker = 2^(r+1) := by
    rw [← exact_kernel loc δ h2]
    have h : Function.Injective (includeKernel loc δ) :=
      fun _ _ e => Subtype.ext (congrArg (fun z : selmer loc δ => (z : H)) e)
    rw [← Nat.card_congr (Equiv.ofBijective (includeKernel loc δ).rangeRestrict
      ⟨fun _ _ e => h (congrArg Subtype.val e), (includeKernel loc δ).rangeRestrict_surjective⟩),
      ← ex,← AddSubgroup.index_ker,pt,point_index r mw two]
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f (onto loc δ h2)).toEquiv,
    ker,mul_comm]
  rfl

lemma propagate_large (D : Data) (diag : ℕ → Bool) (p : diag 797 = false) (q : diag 1181 = false)
    (equal : ∀ i j, D.good i → D.good j → 797 ≤ i → 797 ≤ j →
      D.side i = D.side j → i ≠ j → D.edge i j = false → diag i = diag j) :
    ∀ i, D.good i → 797 ≤ i → diag i = false := by
  intro i good large
  let v := if D.side i then 1181 else 797
  have seed : D.good v ∧ D.side v = D.side i ∧ 797 ≤ v ∧ diag v = false := by
    unfold v
    cases D.side i
    · exact ⟨D.p0.1,D.p0.2,by decide,p⟩
    · exact ⟨D.q0.1,D.q0.2,by decide,q⟩
  obtain ⟨j,hj,hc,h⟩ := D.choose {i,v} (D.side i) (fun _ => false)
  obtain ⟨ij,e⟩ := h i (by simp) good
  obtain ⟨vj,e'⟩ := h v (by simp) seed.1
  exact (equal i j good hj large (by omega) hc.symm ij.ne e).trans
    ((equal v j seed.1 hj seed.2.2.1 (by omega) (seed.2.1.trans hc.symm) vj.ne e').symm.trans seed.2.2.2)

#print axioms pairedB
#print axioms selmer_size
#print axioms propagate_large
end
end Seven.Tower.Uniform
