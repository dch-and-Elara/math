import SS3.Realized
import SS3.MinimalPair
import SS3.LowJoin
import SS3.LowIndex

/-! The two contributions to the change in defect from P to L. -/
namespace SS3
open Set Journal.Weights
open scoped Classical
noncomputable section
variable {G E : Type*} [AddCommGroup G] [Finite G] {M : Matroid E} {W : E → Set G}
variable {P Q L : AddSubgroup G}

def mark (A : Set G) (x : G) : ℕ := if x ∈ A then 1 else 0

omit [AddCommGroup G] in
theorem total_mark (A : Set G) : total (mark A) = A.ncard := finsum_mem A

omit [Finite G] in
theorem mark_invariant {A : Set G} (hp : P ≤ periods A) : Invariant P (mark A) := by
  intro x p h
  simp only [mark, mem_periods.mp (hp h) x]

omit [AddCommGroup G] in
theorem total_plus (f g : G → ℕ) : total (fun x => f x + g x) = total f + total g := by
  let := Fintype.ofFinite G
  simp only [total, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

omit [AddCommGroup G] in
theorem total_sub_add {f g : G → ℕ} (h : ∀ x, g x ≤ f x) :
    total (fun x => f x - g x) + total g = total f := by
  rw [← total_plus]
  exact congrArg total (funext fun x => Nat.sub_add_cancel (h x))

theorem restore_incl (h : P ≤ L) (R : G → ℕ) (x : G) :
    restore P R x ≤ restore L R x := by
  have ht := le_restore L (restore P R) x
  rwa [← restore_sup_eq, sup_of_le_left h] at ht

def layer (S : Set G) (R : G → ℕ) (L P : AddSubgroup G) (x : G) : ℕ :=
  (restore L R x - restore P R x) + mark (core P S \ core L S) x

def available (S : Set G) (R : G → ℕ) (L : AddSubgroup G) (x : G) : ℕ :=
  (restore L R x - R x) + mark (S \ core L S) x

theorem layer_invariant (S : Set G) (R : G → ℕ) (h : P ≤ L) :
    Invariant P (layer S R L P) := by
  intro x p hp
  simp only [layer,restore_invariant L R x p (h hp),restore_invariant P R x p hp,
    mark, mem_sdiff,mem_periods.mp (le_periods_core P S hp) x,
    mem_periods.mp (le_periods_core L S (h hp)) x]

theorem layer_le (S : Set G) (R : G → ℕ) (L P : AddSubgroup G) (x : G) :
    layer S R L P x ≤ available S R L x := by
  apply Nat.add_le_add (tsub_le_tsub_left (le_restore P R x) _)
  unfold mark
  split
  next h =>
    rw [ite_eq_left (show x ∈ S \ core L S from ⟨core_subset P S h.1,h.2⟩)]
  next => exact Nat.zero_le _

theorem LeastLow.total_available (hl : LeastLow M W L) (hb : Bad M W) :
    total (available (sums M W) (profile M W) L) + 3 ≤ Nat.card L := by
  unfold available
  rw [total_plus,total_mark]
  have he := total_sub_add (le_restore L (profile M W))
  have hc := ncard_sdiff_add_ncard_of_subset (core_subset L (sums M W))
  have ht := hb.defect_add L
  have hu : defect (sums M W) (profile M W) L ≤ Nat.card L := hl.1
  have h3 := hb.total_excess
  omega

theorem LeastLow.total_layer (hl : LeastLow M W L) (hb : Bad M W)
    (hp : Narrow M W P) (hlp : P < L) :
    total (layer (sums M W) (profile M W) L P) + 2 * Nat.card P = Nat.card L := by
  unfold layer
  rw [total_plus,total_mark]
  have he := total_sub_add (restore_incl hlp.le (profile M W))
  have hc := ncard_sdiff_add_ncard_of_subset (core_antitone (sums M W) hlp.le)
  have ht := hb.defect_add L
  have ht' := hb.defect_add P
  have hu : defect (sums M W) (profile M W) L = Nat.card L :=
    le_antisymm hl.1 (hb.defect_lower L)
  have hp' := (hb.defect_eq_double_of_least_low hl hp hlp.not_ge).1
  omega

end
end SS3
