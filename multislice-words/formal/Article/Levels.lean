import Article.Lex

namespace Multislice.Hook
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1460000
variable {n d : ℕ}

def Chains (σ : Sn n) (i : Fin n) :=
  univ.filter (fun s : Finset (Fin n) => Increasing σ s ∧ ∀ j∈s, j < i ∧ σ j < σ i)
def level (σ : Sn n) (i : Fin n) := (Chains σ i).sup Finset.card

theorem realize (σ : Sn n) (i : Fin n) :
    ∃ A, Increasing σ A ∧ (∀ j∈A, j < i ∧ σ j < σ i) ∧ A.card=level σ i := by
  have e : ∅ ∈ Chains σ i := mem_filter.mpr ⟨mem_univ _,by simp [Increasing]⟩
  obtain ⟨s,hs,h⟩ := exists_max_image (Chains σ i) Finset.card ⟨_,e⟩
  exact ⟨s,(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2,
    le_antisymm (le_sup (f:=Finset.card) hs) (Finset.sup_le h)⟩

theorem append_top (σ : Sn n) (i : Fin n) :
    ∃ s, Increasing σ s ∧ s.card=level σ i+1 ∧ ∀ j∈s, j ≤ i ∧ σ j ≤ σ i := by
  obtain ⟨A,a,b,c⟩ := realize σ i
  have n : i∉A := fun k => lt_irrefl _ (b _ k).1
  refine ⟨insert i A,?_,by rw [card_insert_of_notMem n,c],?_⟩
  · intro j hj k hk lt
    rcases mem_insert.mp hk with rfl|h
    · exact (b _ ((mem_insert.mp hj).resolve_left lt.ne)).2
    rcases mem_insert.mp hj with rfl|g
    · exact (lt.asymm (b _ h).1).elim
    exact a _ g _ h lt
  intro j hj
  rcases mem_insert.mp hj with rfl|h
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨(b j h).1.le,(b j h).2.le⟩

theorem rise (σ : Sn n) {i j} (l : i < j) (e : σ i < σ j) : level σ i < level σ j := by
  obtain ⟨s,a,b,c⟩ := append_top σ i
  have g : s∈Chains σ j := mem_filter.mpr ⟨mem_univ _,a,fun k t =>
    ⟨(c _ t).1.trans_lt l,(c _ t).2.trans_lt e⟩⟩
  exact b.ge.trans (le_sup (f:=Finset.card) g)

theorem few {σ : Sn n} (bad : ¬Good d σ) : (univ.image (level σ)).card < n-d := by
  have e : 0 < n-d := by
    by_contra! t; exact bad ⟨∅,t,by simp [Increasing]⟩
  have l : univ.image (level σ) ⊆ range (n-d-1) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨s,k,v,_⟩ := append_top σ i
    have h : s.card < n-d := lt_of_not_ge (fun g => bad ⟨_,g,k⟩)
    exact mem_range.mpr (by omega)
  exact (card_le_card l).trans_lt (by rw [card_range];omega)

theorem last_check (σ : Sn n) (τ : young (level σ)) (ne : τ≠1) :
    before (σ * τ.val) σ := by
  obtain ⟨i,h,e⟩ := first (σ:=τ.val) (fun u => ne (Subtype.ext u))
  refine ⟨i,fun j k => by rw [Perm.mul_apply,h j k],?_⟩
  rw [Perm.mul_apply]
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun g => e.ne (σ.injective g).symm)
  exact fun u => (rise σ e u).ne (stays τ i).symm



end
end Multislice.Hook
