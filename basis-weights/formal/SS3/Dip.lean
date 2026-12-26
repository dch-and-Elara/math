import SS3.Layer
import SS3.Grid

/-! A full orbit where only one of the realized minimal subgroups has
a remaining rank deficit. -/
namespace SS3
open Set Journal.Weights
open scoped Classical
variable {G E : Type*} [AddCommGroup G] [Finite G] {M : Matroid E} {W : E → Set G}
variable {P Q L : AddSubgroup G} {a b : G}

structure Dip (M : Matroid E) (W : E → Set G) (L P : AddSubgroup G) (a : G) : Prop where
  realized : Realized M W L P
  lt : ∀ x ∈ orbit P a, restore P (profile M W) x < restore L (profile M W) x
  other : ∀ Q, Realized M W L Q → P ≠ Q → ∀ x ∈ orbit P a,
    restore Q (profile M W) x = restore L (profile M W) x

local notation "R" => profile M W
local notation "S" => sums M W

theorem Dip.mark_le (ha : Dip M W L P a) (x : G) :
    mark (orbit P a) x ≤ restore L R x - restore P R x := by
  unfold mark
  split
  next h => have := ha.lt x h; omega
  next => exact Nat.zero_le _

theorem Dip.le_layer (ha : Dip M W L P a) (x : G) :
    mark (orbit P a) x ≤ layer S R L P x := (ha.mark_le x).trans (Nat.le_add_right _ _)

theorem Dip.other_add (ha : Dip M W L P a) (hq : Realized M W L Q) (hne : P ≠ Q)
    (x : G) : mark (orbit P a) x + layer S R L Q x ≤ available S R L x := by
  by_cases h : x ∈ orbit P a
  · have hr := le_restore P R x
    have ht := ha.lt x h
    have hs : mark (core Q S \ core L S) x ≤ mark (S \ core L S) x := by
      unfold mark
      split
      next he => rw [ite_eq_left (show x ∈ S \ core L S from ⟨core_subset Q S he.1,he.2⟩)]
      next => exact Nat.zero_le _
    unfold layer available
    rw [ha.other Q hq hne x h, Nat.sub_self, zero_add]
    have hm := ha.mark_le x
    omega
  · rw [show mark (orbit P a) x = 0 from ite_eq_right h, zero_add]
    exact layer_le S R L Q x

theorem Dip.disjoint (ha : Dip M W L P a) (hb : Dip M W L Q b) (hne : P ≠ Q) :
    Disjoint (orbit P a) (orbit Q b) :=
  disjoint_left.mpr fun x hx hy => (hb.lt x hy).ne (ha.other Q hb.realized hne x hx)

variable [Finite E]

theorem Dip.index_four (ha : Dip M W L P a) (hb : Bad M W) (hl : LeastLow M W L) :
    4 * Nat.card P ≤ Nat.card L := by
  have hlt := ha.realized.1.lt_least hb hl
  obtain ⟨z,hz,hn⟩ := ha.realized.exists_partial hb
  have hc := larger_core_card hlt.le hz hn
  have hd := ncard_sdiff_add_ncard_of_subset (core_antitone S hlt.le)
  have h := hl.total_layer hb ha.realized.1.1 hlt
  unfold layer at h
  rw [total_plus, total_mark] at h
  have ht := total_mono ha.mark_le
  rw [total_mark,ncard_orbit] at ht
  omega

theorem Dip.no_third (hb : Bad M W) (hl : LeastLow M W L)
    {X : AddSubgroup G} (hx : Realized M W L X)
    (ha : Dip M W L P a) (hc : Dip M W L Q b)
    (hpx : P ≠ X) (hqx : Q ≠ X) (hpq : P ≠ Q)
    (h1 : Nat.card X ≤ Nat.card P) (h2 : Nat.card X ≤ Nat.card Q) : False := by
  have hf (x : G) : mark (orbit P a) x + mark (orbit Q b) x + layer S R L X x ≤
      available S R L x := by
    by_cases h : x ∈ orbit P a
    · have hn := disjoint_left.mp (ha.disjoint hc hpq) h
      rw [show mark (orbit Q b) x = 0 from ite_eq_right hn,add_zero]
      exact ha.other_add hx hpx x
    · rw [show mark (orbit P a) x = 0 from ite_eq_right h,zero_add]
      exact hc.other_add hx hqx x
  have hh := total_mono hf
  rw [total_plus,total_plus,total_mark,total_mark,ncard_orbit,ncard_orbit] at hh
  have hu := hl.total_available hb
  have ht := hl.total_layer hb hx.1.1 (hx.1.lt_least hb hl)
  omega

end SS3
