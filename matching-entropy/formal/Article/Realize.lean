import Article.Score

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable {A S : Family E} {x : E→ℝ}

theorem Prob.exists [Fintype J] {p : J→ℝ} (a : Prob p) : ∃ i,p i ≠0 := by
  by_contra! b
  have k := a.total
  simp [b] at k

theorem realize [Fintype J] {p : J→ℝ} (a : Prob p) (M : J→Finset E)
    (k : ∀ i,p i≠0 → M i∈S) (d : ∀ i j,p i≠0 → p j≠0 → M i=M j → i=j)
    (m : ∀ e,∑ i,p i * coord (M i) e = x e) :
    x∈hull S ∧ entropy p ≤ H S x := by
  obtain ⟨j,b⟩ := a.exists
  let f (i : J) : S := if h : p i ≠ 0 then ⟨M i,k i h⟩ else ⟨M j,k j b⟩
  have g (i) (hi : p i ≠ 0) : (f i).val = M i := by simp [f,hi]
  have h : entropy (push p f) = entropy p := by
    refine no_loss _ _ (fun i j hi hj eq => d _ _ hi hj ?_)
    rw [←g i hi,←g j hj,eq]
  have r : mean S (push p f) = x := by
    ext e;rw [point,recode (g:=Subtype.val) g,m]
  exact ⟨⟨_,pushed a _,r⟩,by rw [←h,←r];apply below;apply pushed a⟩

theorem move {p : A→ℝ} (a : Prob p) (k : ∀ i,p i≠0 → i.val∈S) :
    mean A p∈hull S ∧ entropy p ≤ H S (mean A p) :=
  realize a Subtype.val k (fun _ _ _ _ => Subtype.ext) (fun e => (point A p e).symm)

theorem included (h : A⊆S) (m : x∈hull A) : x∈hull S ∧ H A x ≤ H S x := by
  obtain ⟨p,w,rfl,g⟩ := attains A m
  rw [←g];exact move w (fun i _ => h i.property)

theorem nozero {p : A→ℝ} (w : Prob p) {i} (a : p i≠0) {e} (b : e∈i.val) :
    0 < mean A p e := by
  rw [line]
  exact lt_of_lt_of_le ((w.nonneg i).lt_of_ne a.symm)
    (single_le_sum (f:=p) (fun _ _ => w.nonneg _) (mem_filter.mpr ⟨mem_univ _,b⟩))

def restrict (S : Family E) (s : Finset E) := S.filter fun M => M⊆s

theorem restricted {s : Finset E} (m : x∈hull S) (r : ∀ e,0 < x e → e∈s) :
    x∈hull (restrict S s) ∧ H (restrict S s) x=H S x := by
  obtain ⟨p,w,rfl,g⟩ := attains S m
  have z := move (S:=restrict S s) w fun i hi =>
    mem_filter.mpr ⟨i.property,fun e he => r e (nozero w hi he)⟩
  exact ⟨z.1,le_antisymm (included (filter_subset _ _) z.1).2 (g ▸ z.2)⟩

end
end MatchingEntropy
