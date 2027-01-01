import Article.Continuity

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

/-- Edge labels with no occurrences are allowed padding. Every other
    label occurs at exactly two distinct vertices. -/
structure Net (V E : Type) where
  verts : Finset V
  star : V → Finset E
  even : ∀ e, (verts.filter fun v => e∈star v).card = 0 ∨
              (verts.filter fun v => e∈star v).card = 2

namespace Net
variable (G : Net V E)
def ends (T : Finset V) (e : E) := T.filter fun v => e∈G.star v
def cut [Fintype E] (T : Finset V) := univ.filter fun e => (G.ends T e).card = 1
def live := G.verts.biUnion G.star

@[simp] theorem live_iff (e : E) : e∈G.live ↔ ∃ v∈G.verts,e∈G.star v := mem_biUnion
theorem active (e : E) :
    (G.ends G.verts e).card = if e∈G.live then 2 else 0 := by
  have a : e∈G.live ↔ 0 < (G.ends G.verts e).card := by simp [card_pos,Finset.Nonempty,ends]
  have h : (G.ends G.verts e).card = 0 ∨ (G.ends G.verts e).card = 2 := G.even e
  split
  next v => exact h.resolve_left (a.mp v).ne'
  next v => exact Nat.eq_zero_of_not_pos (mt a.mpr v)

theorem star_sub {v} (h : v∈G.verts) : G.star v ⊆ G.live :=
  fun _ a => (G.live_iff _).mpr ⟨v,h,a⟩

def Perfect (M : Finset E) := M ⊆ G.live ∧ ∀ v∈G.verts, (M ∩ G.star v).card = 1
def states := G.live.powerset.filter G.Perfect

@[simp] theorem state {M} : M∈G.states ↔ G.Perfect M := by
  simp only [states,mem_filter,mem_powerset,and_iff_right_iff_imp]
  exact fun h => h.1

theorem valid (M : G.states) : G.Perfect M.val := G.state.mp M.property

theorem sum_stars (T : Finset V) (s : Finset E) (f : E→ℝ) :
    ∑ v∈T,∑ e∈s ∩ G.star v,f e = ∑ e∈s, (G.ends T e).card * f e := by
  simp only [←filter_mem_eq_inter,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [←sum_filter,ends,sum_const,nsmul_eq_mul]

theorem star_card (A : Finset E) (T : Finset V) :
    ∑ v∈T,(A ∩ G.star v).card = ∑ e∈A,(G.ends T e).card := by
  have a := G.sum_stars T A (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at a
  exact_mod_cast a

theorem size {A} (h : G.Perfect A) : G.verts.card = 2*A.card := by
  have e := G.star_card A G.verts
  rw [sum_congr rfl h.2,sum_congr rfl (g:=fun _ => 2)
    (fun i hi => (G.active i).trans (ite_eq_left (h.1 hi)))] at e
  simpa [mul_comm] using e

theorem count {A} (h : G.Perfect A) {T} (ht : T⊆G.verts) :
    ∑ e∈A,(G.ends T e).card = T.card := by
  rw [←star_card,sum_congr rfl (fun i hi => h.2 i (ht hi))];simp

variable [Fintype E]

@[simp] theorem crossing (T : Finset V) (e) : e∈G.cut T ↔ (G.ends T e).card = 1 := by
  simp [cut]

omit [Fintype E] in
theorem inside {S T} (h : S⊆T) (e) : G.ends S e ⊆ G.ends T e :=
  filter_subset_filter _ h

omit [Fintype E] in
theorem ends_split {S} (h : S⊆G.verts) (e) :
    (G.ends S e).card + (G.ends (G.verts \ S) e).card = (G.ends G.verts e).card := by
  have k : G.ends (G.verts \ S) e = G.ends G.verts e \ G.ends S e := by
    ext;simp [ends];tauto
  rw [k,add_comm,card_sdiff_add_card_eq_card (G.inside h e)]

theorem complement {S} (h : S⊆G.verts) : G.cut (G.verts \ S) = G.cut S := by
  ext e
  rw [crossing,crossing]
  have k := G.ends_split h e
  rw [active] at k
  split at k <;> omega

theorem cut_one (v : V) : G.cut {v} = G.star v := by
  ext e
  rw [crossing];simp [ends,filter_singleton];split <;> simp_all

theorem cut_sub {S} (h : S⊆G.verts) : G.cut S ⊆ G.live := by
  intro e he
  have k := card_le_card (G.inside h e)
  rw [active,(G.crossing _ _).mp he] at k
  split at k <;> simp_all

theorem odd_cut {M} (h : G.Perfect M) {S} (hs : S⊆G.verts) (o : Odd S.card) :
    1 ≤ (M ∩ G.cut S).card := by
  by_contra! m
  have z := card_eq_zero.mp (show (M ∩ G.cut S).card=0 by omega)
  have k : Even (∑ e∈M, (G.ends S e).card) := by
    rw [even_iff_two_dvd];apply dvd_sum
    intro e he
    have a : (G.ends S e).card ≠ 1 := by
      intro b
      have t : e∈M ∩ G.cut S := mem_inter.mpr ⟨he,(G.crossing _ _).mpr b⟩
      simp [z] at t
    have b := card_le_card (G.inside hs e)
    rw [active,ite_eq_left (h.1 he)] at b
    rcases (show (G.ends S e).card=0 ∨ (G.ends S e).card=2 by omega) with d|d <;> simp [d]
  rw [G.count h hs] at k
  exact (Nat.not_even_iff_odd.mpr o) k

end Net

end
end MatchingEntropy
