import Network.SourceProgressions

namespace Network.Source
open Set Relation

/-- Approximating each term within one step preserves chains with bounded
    successive distances and unbounded endpoint-to-step ratios. -/
theorem near_progressions_full {K : Set ℝ}
    (h : ∀ n : ℕ, 0 < n → ∃ a r : ℝ, 0 < r ∧
      ∀ i : ℕ, i ≤ n → ∃ z ∈ K, dist z (a+i*r) ≤ r) : assouadDim K = 1 := by
  have hle : assouadDim K ≤ 1 := csInf_le ⟨0,fun _ h => h.1⟩ ⟨zero_le_one,assouad_cover_one K⟩
  apply le_antisymm hle
  by_contra! hh
  obtain ⟨u,hu,hu'⟩ := exists_between hh
  obtain ⟨hu₀,hcov⟩ := assouad_cover_above hu
  obtain ⟨D,hD,hchain⟩ := subcritical_chain_bound hu₀ hu' hcov
  obtain ⟨n,hn⟩ := exists_nat_gt (3*D+2)
  have hn' : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  obtain ⟨a,r,hr,hp⟩ := h n hn'
  choose z hz hd using fun i : Fin (n+1) => hp i (by omega)
  let x (i : Fin (n+1)) : K := ⟨z i,hz i⟩
  have he (i : ℕ) (hi : i ≤ n) : ChainAt (3*r) (x 0) (x ⟨i,by omega⟩) := by
    induction i with
    | zero => exact ReflTransGen.refl
    | succ i ih =>
      refine ReflTransGen.tail (ih (by omega)) ?_
      let j : Fin (n+1) := ⟨i,by omega⟩
      let k : Fin (n+1) := ⟨i+1,by omega⟩
      change dist (z j) (z k) ≤ _
      have hm : dist (a+(j:ℕ)*r) (a+(k:ℕ)*r) = r := by
        rw [Real.dist_eq]
        change |a+(i:ℝ)*r-(a+((i+1:ℕ):ℝ)*r)| = r
        push_cast
        rw [show a+(i:ℝ)*r-(a+(i+1:ℝ)*r) = -r by ring,abs_neg,abs_of_pos hr]
      linarith [dist_triangle (z j) (a+(j:ℕ)*r) (z k),
        dist_triangle (a+(j:ℕ)*r) (a+(k:ℕ)*r) (z k), dist_comm (z k) (a+(k:ℕ)*r), hd j,hd k]
  let j : Fin (n+1) := ⟨n,by omega⟩
  have hz' := hchain (3*r) (by positivity) _ _ (he n le_rfl)
  change dist (z 0) (z j) ≤ _ at hz'
  have hb : dist (a+(0:Fin (n+1)).val*r) (a+j.val*r) = n*r := by
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,Real.dist_eq,j]
    rw [show a-(a+(n:ℝ)*r) = -(n*r) by ring,abs_neg,abs_of_nonneg (by positivity)]
  have hdist := dist_triangle (a+(0:Fin (n+1)).val*r) (z 0) (a+j.val*r)
  have hdist' := dist_triangle (z 0) (z j) (a+j.val*r)
  rw [hb,dist_comm (a+(0:Fin (n+1)).val*r) (z 0)] at hdist
  have hlin : (n:ℝ)*r ≤ (3*D+2)*r := by linarith [hd 0,hd j]
  exact (mul_lt_mul_of_pos_right hn hr).not_ge hlin

#print axioms Network.Source.near_progressions_full
end Network.Source
