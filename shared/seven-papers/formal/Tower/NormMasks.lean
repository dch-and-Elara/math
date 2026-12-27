import Descent.OddArchive
import Descent.DyadicArchive
import Tower.NormMaps

namespace Seven.Tower.Norm
open Seven.Descent Archive OddArchive

structure Row where
  left : List ℕ
  right : List ℕ

def real (r : Run) : List ℕ :=
  ((r.realRow.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta)).map
    fun x => (checkedMask r.side.boxes x).getD 0)

def dyadic (r : DyadicRow) : List ℕ :=
  r.witnessValues.map fun w => w.exponent % 2 + 2*w.unitBits

def odd (r : CheckedRow) : List ℕ :=
  r.certificate.witnesses.map fun ws => ws.foldr
    (fun w n => ((w.division.map Prod.fst).getD 0) % 2 + 2*w.bit.toNat + 4*n) 0

/-- The unramified line at a good inert odd prime is the unit bit. -/
def inert : List ℕ := [2]

def aRow (b : Bool) : Fin 6 → Row
  | 0 => if b then ⟨real J2,real J3⟩ else ⟨real J0,real J1⟩
  | 1 => if b then ⟨dyadic DyadicArchive.J2row,dyadic DyadicArchive.J3row⟩
         else ⟨dyadic DyadicArchive.J0row,dyadic DyadicArchive.J1row⟩
  | 2 => if b then ⟨odd J2_2,odd J3_2⟩ else ⟨odd J0_2,odd J1_2⟩
  | 3 => if b then ⟨odd J2_3,odd J3_3⟩ else ⟨odd J0_3,odd J1_3⟩
  | 4 => if b then ⟨odd J2_5,odd J3_5⟩ else ⟨odd J0_4,odd J1_4⟩
  | 5 => if b then ⟨inert,odd J3_6⟩ else ⟨inert,odd J1_5⟩

def bRow : Fin 4 → Row
  | 0 => ⟨real J0,real J2⟩
  | 1 => ⟨dyadic DyadicArchive.J0row,dyadic DyadicArchive.J2row⟩
  | 2 => ⟨odd J0_3,odd J2_3⟩
  | 3 => ⟨odd J0_4,odd J2_5⟩

def bRam (q : Bool) : Row := ⟨inert,if q then odd J2_6 else odd J2_4⟩

def Row.cross (r : Row) := (spanOf r.left).filter fun x => decide (x ∈ spanOf r.right)
def Row.ratio (r : Row) := (spanOf r.left).length / r.cross.length

set_option maxHeartbeats 1800000 in
theorem a_table (b : Bool) (i : Fin 6) :
    (aRow b i).ratio = ![4,1,1,1,2,2] i := by
  cases b <;> fin_cases i <;> decide +kernel

set_option maxHeartbeats 1800000 in
theorem b_table (i : Fin 4) :
    (bRow i).ratio = ![4,1,1,1] i := by
  fin_cases i <;> decide +kernel

theorem b_ram (q : Bool) : (bRam q).ratio = 2 := by cases q <;> decide +kernel

/-- The local squareclass interpretation is separate from the finite
calculation. There is no dimension, index or intersection count in this predicate. -/
def Interprets {U A B : Type} [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    (Q : Points A B U) (r : Row) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (k : A →+ C) (l : B →+ C) (mask : C → ℕ),
    Function.Injective mask ∧ (∀ x, x ∈ Q.n.range ↔ k x ∈ l.range) ∧
    Set.image mask k.range = {t | t ∈ spanOf r.left} ∧
    Set.image mask l.range = {t | t ∈ spanOf r.right}

private theorem size_masks {C : Type} (S : Set C) (f : C → ℕ) (hf : Function.Injective f)
    (xs : List ℕ) (h : Set.image f S = {t | t ∈ xs}) (hn : xs.Nodup) :
    Nat.card S = xs.length := by
  rw [Nat.card_coe_set_eq,← Set.ncard_image_of_injective S hf,h]
  have e : {t | t ∈ xs} = (xs.toFinset : Set ℕ) := by ext; simp
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup hn]

theorem Interprets.index {U A B : Type} [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    {Q : Points A B U} {r : Row} (h : Interprets Q r) : Q.n.range.index = r.ratio := by
  obtain ⟨C,_,k,l,f,hf,he,hk,hl⟩ := h
  have hem : Q.n.range = l.range.comap k := AddSubgroup.ext he
  have hc : Set.image f (↑(l.range ⊓ k.range : AddSubgroup C)) = {t | t ∈ r.cross} := by
    change Set.image f ((l.range : Set C) ∩ (k.range : Set C)) = _
    rw [Set.image_inter hf,hl,hk]
    ext; simp [Row.cross,and_comm]
  have hlc := size_masks _ _ hf _ hc ((spanLaw r.left).nodup.filter _)
  have eq := l.range.relIndex_mul_card k.range
  change Nat.card ↥(l.range ⊓ k.range : AddSubgroup C) = r.cross.length at hlc
  have hkl : Nat.card k.range = (spanOf r.left).length :=
    size_masks _ _ hf _ hk (spanLaw r.left).nodup
  rw [hlc,hkl] at eq
  have hn : 0 < r.cross.length := List.length_pos_of_mem (a := 0)
    (by simp [Row.cross,(spanLaw r.left).zero,(spanLaw r.right).zero])
  rw [hem,AddSubgroup.index_comap,Row.ratio,← eq,Nat.mul_div_cancel _ hn]

#print axioms a_table
#print axioms b_table
#print axioms b_ram
#print axioms Interprets.index
end Seven.Tower.Norm
