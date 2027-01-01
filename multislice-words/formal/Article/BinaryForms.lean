import Article.Derivative

namespace Multislice
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1040000
variable {I B G : Type} [AddCommGroup G] {S : Finset (Word I B)} {R : Finset I}
    {f : Word I B → G} {d : ℕ}

/-- A linear form on binary subsets, written in the support of its coefficients. -/
def bit (L z : Finset I) := (L ∩ z).card % 2

theorem bit_insert {L z : Finset I} {p} (n : p∉z) :
    bit L (insert p z) = if p∈L then 1-bit L z else bit L z := by
  unfold bit
  split
  next h =>
    rw [inter_insert_of_mem h,card_insert_of_notMem (by simp [n])]
    omega
  next h => rw [inter_insert_of_notMem h]

theorem bit_add (L z u : Finset I) : bit L (z ∆ u) = (bit L z + bit L u) % 2 := by
  let A := L ∩ z
  let B := L ∩ u
  have e : L ∩ (z ∆ u) = (A ∪ B) \ (A ∩ B) := by
    ext i; simp only [A,B,mem_inter,mem_symmDiff,mem_sdiff,mem_union];tauto
  have k := card_union_add_card_inter A B
  have g : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have j := card_le_card g
  change (L ∩ (z ∆ u)).card % 2 = (A.card % 2 + B.card % 2) % 2
  rw [e,card_sdiff_of_subset g]
  omega

theorem stays_in {K z u : Finset I} (z0 : z⊆K) (u0 : u⊆K) : z ∆ u ⊆ K := by
  intro i h
  rcases mem_symmDiff.mp h with e|e
  · exact z0 e.1
  exact u0 e.1

namespace Cube
variable (C : Cube R S f d)

theorem linear (i : I) {z} (hz : z⊆C.K) :
    C.w z i = C.w ∅ i ↔ bit (C.form i) z=0 := by
  induction z using Finset.induction_on with
  | empty => simp [bit]
  | @insert p z n ih =>
    obtain ⟨hp,g⟩ := insert_subset_iff.mp hz
    have e := C.changes i hp g n
    have j := C.letters2 (i:=i) (insert p z) z hz g
    have k := ih g
    rw [bit_insert n]
    have l : bit (C.form i) z < 2 := Nat.mod_lt _ (by decide)
    split
    next h =>
      have a := e.mpr h
      have ne : ¬ (C.w (insert p z) i = C.w ∅ i ↔ C.w z i = C.w ∅ i) := mt j.mpr a
      rw [show 1-bit (C.form i) z=0 ↔ bit (C.form i) z≠0 by omega]
      tauto
    next h =>
      rw [not_ne_iff.mp (mt e.mp h)]
      exact k

theorem projection_form {i} (hi : i∈C.K) : C.form i={i} := by
  ext p
  rw [form,mem_filter,mem_singleton]
  by_cases a : p∈C.K
  · rw [C.projection (singleton_subset_iff.mpr a) hi]
    simp [a,eq_comm]
  simp [a,show p≠i from fun e => a (e.symm ▸ hi)]

theorem equal_bit (i : I) {z u} (k : z⊆C.K) (l : u⊆C.K) :
    C.w z i=C.w u i ↔ bit (C.form i) z = bit (C.form i) u := by
  rw [C.letters2 _ _ k l,C.linear i k,C.linear i l]
  unfold bit;omega

theorem translate (i : I) {z u v} (k : z⊆C.K) (l : u⊆C.K) (s : v⊆C.K) :
    C.w (v ∆ (z ∆ u)) i = C.w v i ↔ C.w z i = C.w u i := by
  rw [C.equal_bit i (stays_in s (stays_in k l)) s,C.equal_bit i k l,bit_add,bit_add]
  unfold bit;omega

theorem opposite (i : I) {p} (hp : p∈C.K) {z} (h : z⊆C.K) :
    C.w (z ∆ {p}) i ≠ C.w z i ↔ p ∈ C.form i := by
  have p0 := singleton_subset_iff.mpr hp
  rw [ne_eq,C.equal_bit i (stays_in h p0) h,bit_add]
  have k : bit (C.form i) z=0 ∨ bit (C.form i) z=1 := by unfold bit;omega
  by_cases e : p∈C.form i
  · have n : bit (C.form i) {p}=1 := by simp [bit,e]
    rcases k with k|k <;> simp [n,k,e]
  have n : bit (C.form i) {p}=0 := by simp [bit,e]
  rcases k with k|k <;> simp [n,k,e]

theorem toggled {p} (hp : p∈C.K) {z} (h : z⊆C.K) :
    f (C.w (z ∆ {p})) = - f (C.w z) := by
  rw [C.sign _ (stays_in h (singleton_subset_iff.mpr hp)),C.sign _ h]
  by_cases e : p∈z
  · have g : z ∆ {p} = z.erase p := by ext i;simp [mem_symmDiff];grind
    rw [g,←card_erase_add_one e,pow_succ,mul_neg_one,neg_smul,neg_neg]
  have g : z ∆ {p} = insert p z := by ext i;simp [mem_symmDiff];grind
  rw [g,card_insert_of_notMem e,pow_succ,mul_neg_one,neg_smul]

end Cube
end
end Multislice
