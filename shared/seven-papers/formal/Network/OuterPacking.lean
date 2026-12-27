import Network.TypicalWords

namespace Network

open Finset

variable {a d : ℕ}

/-- A real-valued count of disagreeing coordinates. -/
noncomputable def misses (x y : Fin d → Fin a) : ℝ :=
  ∑ k, if x k = y k then (0 : ℝ) else 1

theorem misses_comm (x y : Fin d → Fin a) : misses x y = misses y x := by
  simp only [misses, eq_comm]

theorem misses_triangle (x y z : Fin d → Fin a) :
    misses x z ≤ misses x y + misses y z := by
  unfold misses
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  split_ifs <;> norm_num1
  grind

/-- A fixed positive Hamming radius depending on the finite alphabet. -/
noncomputable def nearWords (x : Fin d → Fin a) :=
  univ.filter fun y => ((a : ℝ)+1) * misses x y ≤ d

theorem nearWords_size (x : Fin d → Fin a) :
    ((nearWords x).card : ℝ) ≤ Real.exp (2*d) := by
  let L := (a : ℝ)+1
  let q (i : Fin d) (u : Fin a) := Real.exp (-L * (if x i = u then 0 else 1))
  have hsum (i : Fin d) : (∑ u, q i u) ≤ Real.exp 1 := by
    have h : (a : ℝ) * Real.exp (-L) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact le_trans (by dsimp [L]; linarith) (Real.add_one_le_exp L)
    calc
      _ ≤ ∑ u : Fin a, ((if u = x i then (1 : ℝ) else 0) + Real.exp (-L)) := by
        apply sum_le_sum
        intro u _
        by_cases he : u = x i
        · simp [q, he, (Real.exp_pos (-L)).le]
        · simp [q,he,Ne.symm he]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [sum_ite_eq', mem_univ, ite_true]
        linarith [Real.add_one_le_exp 1]
  have hprod (y : Fin d → Fin a) : ∏ i, q i (y i) = Real.exp (-L * misses x y) := by
    simp only [q, misses, mul_sum, Real.exp_sum]
  have hh : ((nearWords x).card : ℝ) * Real.exp (-(d : ℝ)) ≤ Real.exp (d : ℝ) := by
    calc
      _ = ∑ _ ∈ nearWords x, Real.exp (-(d : ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ nearWords x, ∏ i, q i (y i) := by
        apply sum_le_sum
        intro y hy
        rw [hprod,Real.exp_le_exp,neg_mul]
        exact neg_le_neg (mem_filter.mp hy).2
      _ ≤ ∑ y : Fin d → Fin a, ∏ i, q i (y i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg fun _ _ =>
          (Real.exp_pos _).le)
      _ ≤ ∏ _ : Fin d, Real.exp 1 := by
        rw [← Fintype.prod_sum q]
        exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => hsum i)
      _ = _ := by rw [← Real.exp_sum]; simp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, ← two_mul] at hh
  exact hh

theorem outer_packing (S : Finset (Fin d → Fin a)) {t : ℕ}
    (hs : (2 : ℝ)^t * Real.exp (2*d) ≤ S.card) :
    ∃ e : Digits 2 t → (Fin d → Fin a), (∀ u, e u ∈ S) ∧
      ∀ u v, u ≠ v → (d : ℝ) < ((a : ℝ)+1) * misses (e u) (e v) := by
  classical
  let sep (x y : Fin d → Fin a) : Prop := (d : ℝ) < ((a : ℝ)+1) * misses x y
  let families := S.powerset.filter (fun C : Finset (Fin d → Fin a) => (↑C : Set (Fin d → Fin a)).Pairwise sep)
  have hne : families.Nonempty := ⟨∅,by simp [families]⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image families Finset.card hne
  obtain ⟨hc,hpair⟩ := mem_filter.mp hC
  have hcs := mem_powerset.mp hc
  have hcover : S ⊆ C.biUnion nearWords := by
    intro x hx
    by_contra h
    have hh (y : Fin d → Fin a) (hy : y ∈ C) : sep y x :=
      lt_of_not_ge fun hle => h (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hle⟩⟩)
    have hnx : x ∉ C := by
      intro hx'
      have he := hh x hx'
      simp [sep,misses] at he
      exact absurd he (not_lt.mpr (Nat.cast_nonneg _))
    have hm : insert x C ∈ families := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hx hcs), ?_⟩
      intro y hy z hz hyz
      rcases mem_insert.mp hy with rfl | hcy <;> rcases mem_insert.mp hz with rfl | hcz
      · exact (hyz rfl).elim
      · unfold sep; rw [misses_comm]; exact hh _ hcz
      · exact hh _ hcy
      · exact hpair hcy hcz hyz
    have hi := hmax _ hm
    rw [card_insert_of_notMem hnx] at hi
    omega
  have hcard : (2 : ℝ)^t ≤ C.card := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (2*d))
    have hi := (card_le_card hcover).trans card_biUnion_le
    calc
      _ ≤ (S.card : ℝ) := hs
      _ ≤ ∑ x ∈ C, ((nearWords x).card : ℝ) := by exact_mod_cast hi
      _ ≤ ∑ _ ∈ C, Real.exp (2*d) := sum_le_sum fun x _ => nearWords_size x
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  obtain ⟨e⟩ : Nonempty (Digits 2 t ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by
    rw [digits_card,Fintype.card_coe]; exact_mod_cast hcard)
  exact ⟨fun u => (e u).val, fun u => hcs (e u).property,
    fun u v huv => hpair (e u).property (e v).property (fun h => huv (e.injective (Subtype.ext h)))⟩

#print axioms Network.outer_packing

end Network
