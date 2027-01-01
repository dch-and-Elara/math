import Wild.Last

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

set_option maxHeartbeats 800000

open Filter Journal.Determinant
variable {j : ℕ} {V : Submodule K E}

open Function
variable {r : ℕ}
theorem transfer (D : Submodule K L) (d : E [⋀^Fin r]→ₗ[L] L)
    (hd : ∀ z : Fin r → E, (∀ i, z i ∈ V) → d z ∈ D)
    (x : Fin j → V) (hj : j < r)
    (h : ∀ c ∈ scalars L (frame L x), ∀ v : V,
      ∃ a : Fin j → L, (∀ i, a i ∈ scalars L (frame L x)) ∧ c • (v:E) - comb L x a ∈ V)
    (z : Fin r → E) (hz : ∀ i, z i ∈ V) (c : L) (hc : c ∈ scalars L (frame L x)) :
    c * d z ∈ D := by
  classical
  let S := Finset.univ.image fun i => (x i:E)
  suffices H : ∀ n : ℕ, ∀ z : Fin r → E, (∀ i, z i ∈ V) →
      (Finset.univ.filter fun i => z i ∉ S).card = n →
      ∀ c ∈ scalars L (frame L x), c * d z ∈ D from H _ z hz rfl c hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hn b hb
    by_cases hh : ∀ i, u i ∈ S
    · have hlt : S.card < (Finset.univ : Finset (Fin r)).card := by
        have hle : S.card ≤ j := Finset.card_image_le.trans (by simp)
        simpa using lt_of_le_of_lt hle hj
      have hni : ¬ Injective u := by
        intro hin
        have he := Finset.card_image_of_injective (Finset.univ : Finset (Fin r)) hin
        exact hlt.not_ge (he ▸ Finset.card_le_card (show Finset.univ.image u ⊆ S by
          rintro _ h
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
          exact hh i))
      obtain ⟨i,k,he,hne⟩ := Function.not_injective_iff.mp hni
      rw [d.map_eq_zero_of_eq u he hne, mul_zero]
      exact D.zero_mem
    obtain ⟨i,hi⟩ := not_forall.mp hh
    obtain ⟨a,ha,hv⟩ := h b hb ⟨u i,hu i⟩
    change b • u i - comb L x a ∈ V at hv
    have move (y : E) (hy : y ∈ V) : ∀ k, update u i y k ∈ V := by
      intro k
      by_cases hk : k = i
      · simpa [hk]
      · rw [update_of_ne hk]; exact hu k
    rw [← smul_eq_mul, ← show d (update u i (b • u i)) = b • d u by
          rw [d.map_update_smul, update_eq_self],
        ← sub_add_cancel (b • u i) (comb L x a), d.map_update_add]
    apply D.add_mem (hd _ (move _ hv))
    change d (update u i (∑ k, a k • (x k:E))) ∈ D
    rw [d.map_update_sum]
    apply D.sum_mem
    intro k _
    rw [d.map_update_smul, smul_eq_mul]
    have hlt : (Finset.univ.filter fun j => update u i (x k:E) j ∉ S).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      constructor
      · intro m hm
        obtain ⟨_,hm⟩ := Finset.mem_filter.mp hm
        have hne : m ≠ i := by
          rintro rfl
          exact hm (by simp [S])
        rw [update_of_ne hne] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
      · intro hsub
        have hbad := hsub (show i ∈ Finset.univ.filter (fun j => u j ∉ S) by simp [hi])
        simp [S] at hbad
        exact hbad k rfl
    exact ih _ hlt _ (move _ (x k).property) rfl _ (ha k)


theorem hyperplane [Infinite K] {D : Submodule K L} (d : E [⋀^Fin r]→ₗ[L] L)
    (dim : finrank K E = r * finrank K L) (hr : 0 < r)
    (hq : 1 < finrank K L)
    (hd : ∀ z : Fin r → E, (∀ i, z i ∈ V) → d z ∈ D)
    (hsc : ∀ c : L, (∀ z : Fin r → E, (∀ i, z i ∈ V) → c * d z ∈ D) →
      ∃ a : K, algebraMap K L a = c) :
    finrank K V + 2 ≤ finrank K L + r := by
  by_cases hn : finrank K V < finrank K L
  · omega
  let P := fun j : ℕ => ∃ x : Fin j → V, (j+1) * finrank K L ≤ finrank K (frame L x)
  have bd (j) (h : P j) : j < r := by
    obtain ⟨x,hx⟩ := h
    have hle := hx.trans (frame L x).finrank_le
    rw [dim] at hle
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  have h0 : P 0 := by
    refine ⟨0,?_⟩
    rw [fdim, zero_add, one_mul]
    omega
  obtain ⟨j,hj,hm⟩ := maxNat P (fun j => j) (fun j h => (bd j h).le) ⟨0,h0⟩
  have hlt := bd j hj
  obtain ⟨u,hu⟩ := hj
  obtain ⟨x,hx⟩ := chooseBest L V j
  have he := (lastLayer x (hu.trans (hx.1 u)) (fun y => by
    by_contra! h
    exact Nat.not_succ_le_self _ (hm (j+1) ⟨y,h⟩))).1
  have hdiv : finrank K L ∣ finrank K (frame L x) := he.symm ▸ dvd_mul_left _ _
  have hscalar (c : L) (hc : c ∈ scalars L (frame L x)) : ∃ a : K, algebraMap K L a = c :=
    hsc c (fun z hz => transfer D d hd x hlt (fun _ h => simultaneous hx hdiv h) z hz c hc)
  have hstrict : j+1 < r := by
    by_contra! h
    have htop := Submodule.eq_top_of_finrank_eq (show finrank K (frame L x) = finrank K E by
      rw [dim, he, show j+1 = r by omega])
    have hsurj : Surjective (Algebra.linearMap K L) := by
      intro c
      apply hscalar
      rw [htop]
      exact fun _ _ => Submodule.mem_top
    have hl := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [finrank_self] at hl
    omega
  have hle := loss hx.1 hscalar
  rw [he, Nat.succ_mul] at hle
  omega

end Wild