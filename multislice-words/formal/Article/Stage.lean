import Article.Consequences

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
variable {I B P G : Type} [Fintype P] [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j : I} {b : B}

def Full (R : Finset I) (S : Finset (Word I B)) (n : ℕ) (i : I) :=
  i∈R ∧ (letters S i).card = n

structure Stage (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B))
    (f : Word I B → G) (a : P) : Prop where
  valid : Valid R μ S f
  exactWeight : S.card = price μ
  tall : Tall μ a
  big : 3 ≤ μ a
  lower : ∀ i, Full R S (μ a) i → ∀ b∈letters S i,
    Classified f (R.erase i) (shorten μ a) (slice S i b)

theorem letters_mono {T : Finset (Word I B)} (le : T⊆S) (i : I) :
    letters T i ⊆ letters S i := Finset.image_mono _ le

theorem slice_sub (S : Finset (Word I B)) (i : I) (b : B) : slice S i b ⊆ S := filter_subset _ _
theorem pin_sub (S : Finset (Word I B)) (K : Finset I) (x : Word I B) : pin S K x ⊆ S :=
  filter_subset _ _

namespace Stage
variable (H : Stage R μ S f a)
include H

theorem pos : 0 < μ a := (by decide : 0<3).trans_le H.big

theorem limit [Fintype B] (hi : i∈R) : (letters S i).card ≤ μ a :=
  alphabet_bound H.valid H.exactWeight H.tall H.pos hi

theorem pivot [Fintype B] : ∃ i, Full R S (μ a) i := by
  obtain ⟨i,hi,l⟩ := movable H.valid H.tall H.pos
  exact ⟨i,hi,le_antisymm (H.limit hi) l⟩

theorem opt [Fintype B] (hi : Full R S (μ a) i) (hb : b∈letters S i) :
    (slice S i b).card = price (shorten μ a) :=
  slice_optimal H.valid H.exactWeight H.tall H.pos hi.1 hi.2 hb

theorem uniform [Fintype B] (hi : Full R S (μ a) i) : Balanced S i :=
  fun _ b _ c => (H.opt hi b).trans (H.opt hi c).symm

theorem next (hi : Full R S (μ a) i) (hb : b∈letters S i) :
    Strong (R.erase i) (shorten μ a) (slice S i b) f := (H.lower i hi b hb).strong

theorem budget : budget μ (μ a-1) + number (shorten μ a) (μ a) < R.card := by
  have g := H.pos
  have e : topSet μ a = insert a (univ.filter (fun b => shorten μ a b=μ a)) := by
    ext b
    rw [topSet,mem_filter,mem_insert,mem_filter]
    by_cases k : b=a <;> simp [shorten,k]
  have n : a ∉ (univ.filter (fun b => shorten μ a b=μ a)) := by
    intro v
    have l := (mem_filter.mp v).2
    rw [shorten,Function.update_self] at l
    omega
  have h := budget_top H.tall g
  rw [e,card_insert_of_notMem n] at h
  rw [H.valid.len,number]
  omega

omit H in
theorem unshortened {b : P} (h : μ b=μ a) (n : b≠a) :
    0 < number (shorten μ a) (μ a) :=
  card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by rw [shorten,Function.update_of_ne n,h]⟩⟩

theorem pinned [Fintype I] (hk : K.card ≤ number (shorten μ a) (μ a)) (x : Word I B) :
    Narrow (R \ K) (μ a-1) (pin S K x) f :=
  compression H.valid ((Nat.add_le_add_left hk _).trans_lt H.budget) _

end Stage

theorem narrow_diff {S T : Finset (Word I B)} {n} (l : T ⊆ S)
    (h : Narrow R n S f) (t : Narrow R n T f) : Narrow R n (S \ T) f := by
  intro c hC x
  have e := h c hC x
  have k := t c hC x
  rw [sum_filter] at e k ⊢
  rw [Finset.sum_sdiff_eq_sub l,e,k,sub_self]

end
end Multislice
