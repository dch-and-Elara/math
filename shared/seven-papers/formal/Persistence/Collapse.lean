import Persistence.Word

open Matrix Filter Set MeasureTheory Width
open scoped Topology BigOperators Classical ENNReal BoundedContinuousFunction
namespace Persistence
noncomputable section

variable {L X I : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    [TopologicalSpace L] [DiscreteTopology L] [CompactSpace X]
variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}

/-- Replace the state component along one orbit by the normalized persistent
column. The labels at all integer times are unchanged. The mark at time
zero is also retained in a proper face, using one genuine return. -/
theorem collapse (G : Gauge B v) {S : Finset I} (p : Path L X)
    (hp : p ∈ hit v S)
    (he : ∀ t : ℤ, B (p t).1 *ᵥ v (p t).2 = v (p (t+1)).2)
    (hw : Weak B v S p)
    (hr : ∃ n : ℕ, 0 < n ∧ shiftPath (n:ℤ) p ∈ hit v S) :
    ∃ q : Path L X, (∀ t, (q t).1 = (p t).1) ∧
      (∀ n : ℕ, shiftPath (n:ℤ) p ∈ hit v S → shiftPath (n:ℤ) q ∈ face v S) ∧
      Tendsto (fun n : ℕ => recurrenceResidual B v G.coord (shiftPath (n:ℤ) q)) atTop (𝓝 0) := by
  let x (n : ℕ) := (p (n:ℤ)).2
  have h (n : ℕ) : B (letters p n) *ᵥ v (x n) = v (x (n+1)) := by
    simpa [letters,x] using he n
  have start : mask v (x 0) = S := by simpa [x] using (show mask v (p 0).2 = S from hp)
  obtain ⟨j,hj,hpos⟩ := persistent G (letters p) x h
  have hjs : j ∈ S := start ▸ (in_mask _ _ _).mpr hj
  obtain ⟨y,hy,hlim⟩ := normalized G (letters p) j hpos
  let q : Path L X := fun t => ((p t).1,y t.toNat)
  have smaller (n : ℕ) (hn : shiftPath (n:ℤ) p ∈ hit v S) : mask v (y n) ⊂ S := by
    have endp : mask v (x n) = S := by simpa [x,hit,shiftPath] using hn
    have sub : mask v (y n) ⊆ S := by
      intro i hi
      rw [← endp,in_mask]
      exact col_support G (letters p) x h j hj n i ((hy _ _).mp ((in_mask _ _ _).mp hi))
    refine ⟨sub,fun hs => ?_⟩
    have hall (i) (hi : i ∈ S) := (hy n i).mp ((in_mask v _ _).mp (hs hi))
    by_cases np : 0 < n
    · exact hw n j np hjs hn hall
    have hn0 : n = 0 := by omega
    subst n
    obtain ⟨k,hk,ret⟩ := hr
    have hk' : mask v (x k) = S := by simpa [x,hit,shiftPath] using ret
    apply hw k j hk hjs ret
    intro i hi
    have single (r) (hr : r ∈ S) : r = j := by
      by_contra e
      simpa [forward,Matrix.one_apply,e] using hall r hr
    rw [single i hi]
    have pos : 0 < v (y k) j := by
      by_contra! e
      have hz : v (y k) = 0 := by
        funext r
        refine le_antisymm (le_of_not_gt fun hp' => ?_) (G.cone _ r)
        have hp'' := col_support G (letters p) x h j hj k r ((hy k r).mp hp')
        have mem : r ∈ S := by rw [← hk',in_mask]; exact hp''
        exact hp'.not_ge (by rwa [single r mem])
      have heq := G.unit (y k)
      rw [hz,G.zero] at heq
      exact zero_ne_one heq
    exact (hy k _).mp pos
  refine ⟨q,fun _ => rfl,fun n hn => ?_,?_⟩
  · simpa [face,shiftPath,q] using smaller n hn
  · have eq (n : ℕ) : recurrenceResidual B v G.coord (shiftPath (n:ℤ) q) =
        residual B v (letters p) y n := by
      change min 1 (∑ i, |(B (q (0+n)).1 *ᵥ v (q (0+n)).2) i - v (q (1+n)).2 i|) = _
      simp [q,residual,letters,add_comm (1:ℤ)]
    simp only [eq]
    exact hlim

#print axioms collapse
end
end Persistence
