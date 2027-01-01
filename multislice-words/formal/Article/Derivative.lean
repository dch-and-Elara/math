import Article.Face

namespace Multislice.Cube
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {I B G : Type} [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}
    (C : Cube R S f d) (i : I)

def trace (z : Finset I) := if C.w z i = C.w ∅ i then f (C.w ∅) else 0
def delta (p : I) (z : Finset I) := C.trace i z - C.trace i (insert p z)
def form := C.K.filter fun p => C.w {p} i ≠ C.w ∅ i

theorem nonzero : f (C.w ∅) ≠ 0 := C.tail.nz _ C.start

theorem trace_sign {z} (s : z⊆C.K) :
    (if C.w z i = C.w ∅ i then f (C.w z) else 0) =
    ((-1:ℤ)^z.card) • C.trace i z := by
  rw [C.sign _ s,trace]
  split <;> simp

theorem square {p q : I} (hp : p∈C.K) (hq : q∈C.K) (ne : p≠q)
    {z} (s : z⊆C.K) (a : p∉z) (b : q∉z) :
    C.delta i p z = C.delta i p (insert q z) := by
  have e := C.face_sum i hp hq ne s a b
  dsimp only at e
  rw [C.trace_sign i s,C.trace_sign i (insert_subset hp s),C.trace_sign i (insert_subset hq s),
    C.trace_sign i (insert_subset hp (insert_subset hq s)),card_insert_of_notMem a,
    card_insert_of_notMem (by simp [ne,a] : p ∉ insert q z),card_insert_of_notMem b] at e
  simp only [pow_succ,mul_neg_one,neg_neg,neg_smul] at e
  have q' (n : ℕ) (x : G) (h : ((-1:ℤ)^n) • x = 0) : x=0 := by
    induction n with
    | zero => simpa using h
    | succ n ih => apply ih;simpa [pow_succ] using h
  apply sub_eq_zero.mp
  apply q' z.card
  rw [delta,delta]
  simp only [smul_sub]
  convert e using 1
  abel

theorem difference {p} (hp : p∈C.K) {z} (s : z⊆C.K) (a : p∉z) :
    C.delta i p z = if p∈C.form i then f (C.w ∅) else 0 := by
  induction z using Finset.induction_on with
  | empty =>
    simp only [delta,trace,form,mem_filter,hp,true_and,ite_true]
    split_ifs <;> simp_all
  | @insert q z b ih =>
    obtain ⟨hq,k⟩ := insert_subset_iff.mp s
    obtain ⟨ne,l⟩ := not_or.mp (mem_insert.not.mp a)
    rw [←C.square i hp hq ne k l b,ih k l]

theorem changes {p} (hp : p∈C.K) {z} (s : z⊆C.K) (a : p∉z) :
    C.w (insert p z) i ≠ C.w z i ↔ p∈C.form i := by
  have e := C.difference i hp s a
  have n := C.nonzero
  rw [delta,trace,trace] at e
  rw [ne_eq,C.letters2 _ _ (insert_subset hp s) s]
  split_ifs at e <;> simp_all

theorem one_form (h : f (C.w ∅)+f (C.w ∅) ≠ 0) : (C.form i).card ≤ 1 := by
  apply card_le_one.mpr
  intro p a q b
  by_contra ne
  have l := C.difference i (mem_filter.mp a).1 (singleton_subset_iff.mpr (mem_filter.mp b).1)
    (by simpa using ne)
  rw [delta,trace,trace,ite_eq_left a,ite_eq_right (mem_filter.mp b).2] at l
  split at l
  · exact h (eq_neg_iff_add_eq_zero.mp (by rw [zero_sub] at l;exact l.symm))
  rw [sub_zero] at l
  exact C.nonzero l.symm

end
end Multislice.Cube
