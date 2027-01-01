import Article.BinaryForms

namespace Multislice
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 960000
variable {I B G : Type} [AddCommGroup G] {S : Finset (Word I B)} {R : Finset I}
    {f : Word I B → G} {d : ℕ}

def Balanced (S : Finset (Word I B)) (i : I) :=
  ∀ b ∈ letters S i, ∀ c ∈ letters S i, (slice S i b).card=(slice S i c).card

theorem Balanced.frequency {i : I} (h : Balanced S i) {b} (hb : b∈letters S i) :
    (letters S i).card * (slice S i b).card = S.card := by
  rw [←weight_eq S i]
  exact (by rw [←smul_eq_mul,←sum_const]
            exact sum_congr rfl fun t ht => h b hb t ht)

theorem two_exchange {x y : Word I B} {i j : I} (hi : i∈R) (hj : j∈R) (ne : i≠j)
    (g : content R x = content R y)
    (e : ∀ k, k≠i → k≠j → x k=y k) (u : x i ≠ y i) :
    x i=y j ∧ x j=y i := by
  have r (b) :
      (if x i=b then 1 else 0) + (if x j=b then 1 else 0) =
      (if y i=b then 1 else 0) + (if y j=b then 1 else 0) := by
    have eq := congrFun g b
    let T := (R.erase i).erase j
    have k : content T x b = content T y b := sum_congr rfl fun l hl => by
      rw [e _ (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1]
    have s (w : Word I B) : content R w b = (if w i=b then 1 else 0) +
        (if w j=b then 1 else 0) + content T w b := by
      unfold content T
      rw [←add_sum_erase R _ hi,←add_sum_erase (R.erase i) _ (mem_erase.mpr ⟨ne.symm,hj⟩),add_assoc]
    rw [s,s,k] at eq
    exact Nat.add_right_cancel eq
  have a := r (x i)
  have b := r (y i)
  simp only [u,Ne.symm u,ite_true,ite_false] at a b
  constructor
  · by_contra h;rw [ite_eq_right (Ne.symm h)] at a;omega
  by_contra h;rw [ite_eq_right h] at b;omega

namespace Cube
variable (C : Cube R S f d)
def flip (L : Finset I) (x : Word I B) := C.w (mask C.K (C.w ∅) x ∆ L)

theorem flip_w {z} (s : z⊆C.K) (L : Finset I) : C.flip L (C.w z) = C.w (z ∆ L) := by
  rw [flip,C.index _ s]

theorem flip_mem {L} (hl : L⊆C.K) (x : Word I B) : C.flip L x ∈ S :=
  C.mem _ (stays_in (filter_subset _ _) hl)

theorem twice {L} (hl : L⊆C.K) {x} (hx : x∈S) : C.flip L (C.flip L x) = x := by
  obtain ⟨z,s,rfl⟩ := C.onto _ hx
  rw [C.flip_w s,C.flip_w (stays_in s hl),symmDiff_symmDiff_cancel_right]

theorem varies {p} (h : p∈C.K) {x} (hx : x∈S) (i : I) :
    C.flip {p} x i ≠ x i ↔ p∈C.form i := by
  obtain ⟨z,s,rfl⟩ := C.onto _ hx
  rw [C.flip_w s,C.opposite i h s]

theorem flip_sign {p} (h : p∈C.K) {x} (hx : x∈S) : f (C.flip {p} x) = -f x := by
  obtain ⟨z,s,rfl⟩ := C.onto _ hx
  rw [C.flip_w s,C.toggled h s]

theorem active {i} (h : 1 < (letters S i).card) : (C.form i).Nonempty := by
  by_contra! e
  have eq (x) (hx : x∈S) : x i=C.w ∅ i := by
    obtain ⟨z,a,rfl⟩ := C.onto _ hx
    rw [C.linear i a,e];simp [bit]
  apply h.not_ge
  exact card_le_one.mpr fun a ha b hb => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (eq _ hx).trans (eq _ hy).symm

include C in
theorem uniform (i : I) : Balanced S i := by
  intro b hb c hc
  by_cases e : b=c
  · rw [e]
  have mn : 1 < (letters S i).card := one_lt_card.mpr ⟨b,hb,c,hc,e⟩
  obtain ⟨p,hp⟩ := C.active mn
  have mp := (mem_filter.mp hp).1
  have s := singleton_subset_iff.mpr mp
  have cross (b c) (ne : b≠c) (k : c∈letters S i) (x) (hx : x∈slice S i b) :
      C.flip {p} x ∈ slice S i c := by
    obtain ⟨xS,xb⟩ := mem_slice.mp hx
    obtain ⟨w,hW,rfl⟩ := mem_image.mp k
    exact mem_slice.mpr ⟨C.flip_mem s x,C.tail.third xS (C.flip_mem s x) hW i
      ((C.varies mp xS i).mpr hp) (xb.trans_ne ne).symm⟩
  exact card_bij' (fun x _ => C.flip {p} x) (fun x _ => C.flip {p} x) (cross b c e hc)
    (cross c b (Ne.symm e) hb) (fun x h => C.twice s (mem_slice.mp h).1)
    (fun x h => C.twice s (mem_slice.mp h).1)

end Cube
end
end Multislice
