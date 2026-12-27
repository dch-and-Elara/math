import Network.OuterFiber
import Network.OuterBooks

namespace Network

open Set Finset MeasureTheory
open scoped ENNReal

variable {a d t : ℕ}

noncomputable def formatHammingBall (r : ℝ) (x : Fin d → Fin a) :
    Finset (Fin d → Fin a) :=
  univ.filter fun y => misses x y ≤ r * d

/-- A tunable Hamming radius allows the grid-boundary probability to decay
    slowly compared with the grid resolution. -/
theorem formatHammingBall_card (r : ℝ) (x : Fin d → Fin a) :
    ((formatHammingBall r x).card : ℝ) ≤
      Real.exp (d*(1+r*Real.log ((a : ℝ)+1))) := by
  classical
  let L := Real.log ((a : ℝ)+1)
  let q (i : Fin d) (u : Fin a) := Real.exp (-L * (if x i = u then 0 else 1))
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hsum (i : Fin d) : (∑ u, q i u) ≤ Real.exp 1 := by
    have h : (a : ℝ) * Real.exp (-L) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      dsimp [L]
      rw [Real.exp_log (by positivity : 0 < (a : ℝ)+1)]
      linarith
    calc
      _ ≤ ∑ u : Fin a, ((if u = x i then (1 : ℝ) else 0) + Real.exp (-L)) := by
        apply sum_le_sum
        intro u _
        by_cases he : u = x i
        · simp [q, he, (Real.exp_pos (-L)).le]
        · simp [q,he,Ne.symm he]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [sum_ite_eq', Finset.mem_univ, ite_true]
        linarith [Real.add_one_le_exp 1]
  have hprod (y : Fin d → Fin a) : ∏ i, q i (y i) = Real.exp (-L * misses x y) := by
    simp only [q, misses, mul_sum, Real.exp_sum]
  have hh : ((formatHammingBall r x).card : ℝ) * Real.exp (-(L*r*d)) ≤ Real.exp (d : ℝ) := by
    calc
      _ = ∑ _ ∈ formatHammingBall r x, Real.exp (-(L*r*d)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ formatHammingBall r x, ∏ i, q i (y i) := by
        apply sum_le_sum
        intro y hy
        rw [hprod,Real.exp_le_exp,neg_mul, mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (mem_filter.mp hy).2 hL)
      _ ≤ ∑ y : Fin d → Fin a, ∏ i, q i (y i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg fun _ _ =>
          (Real.exp_pos _).le)
      _ ≤ ∏ _ : Fin d, Real.exp 1 := by
        rw [← Fintype.prod_sum q]
        exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => hsum i)
      _ = _ := by rw [← Real.exp_sum]; simp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at hh
  convert hh using 2
  dsimp [L]
  ring

theorem format_pack_words (A : Finset (Fin d → Fin a)) (r : ℝ)
    (hr : 0 ≤ r) (hs : (2 : ℝ)^t*Real.exp (d*(1+r*Real.log ((a : ℝ)+1))) ≤ A.card) :
    ∃ e : Digits 2 t → (Fin d → Fin a), (∀ u, e u ∈ A) ∧
      ∀ u v, u ≠ v → r*d < misses (e u) (e v) := by
  classical
  let sep (x y : Fin d → Fin a) : Prop := r*d < misses x y
  let families := A.powerset.filter (fun C : Finset (Fin d → Fin a) => (↑C : Set (Fin d → Fin a)).Pairwise sep)
  have hne : families.Nonempty := ⟨∅,by simp [families]⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image families Finset.card hne
  obtain ⟨hc,hpair⟩ := mem_filter.mp hC
  have hcs := mem_powerset.mp hc
  have hcover : A ⊆ C.biUnion (formatHammingBall r) := by
    intro x hx
    by_contra h
    have hh (y : Fin d → Fin a) (hy : y ∈ C) : sep y x :=
      lt_of_not_ge fun hle => h (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hle⟩⟩)
    have hnx : x ∉ C := by
      intro hx'
      have he := hh x hx'
      simp [sep,misses] at he
      exact (not_lt_of_ge (mul_nonneg hr (Nat.cast_nonneg _))) he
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
    apply le_of_mul_le_mul_right _ (Real.exp_pos (d*(1+r*Real.log ((a : ℝ)+1))))
    have hi := (Finset.card_le_card hcover).trans card_biUnion_le
    calc
      _ ≤ (A.card : ℝ) := hs
      _ ≤ ∑ x ∈ C, ((formatHammingBall r x).card : ℝ) := by exact_mod_cast hi
      _ ≤ ∑ _ ∈ C, Real.exp (d*(1+r*Real.log ((a : ℝ)+1))) := sum_le_sum fun x _ => formatHammingBall_card r x
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  obtain ⟨e⟩ : Nonempty (Digits 2 t ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by
    rw [digits_card,Fintype.card_coe]; exact_mod_cast hcard)
  exact ⟨fun u => (e u).val, fun u => hcs (e u).property,
    fun u v huv => hpair (e u).property (e v).property (fun h => huv (e.injective (Subtype.ext h)))⟩

#print axioms Network.formatHammingBall_card
#print axioms Network.format_pack_words

end Network
