import Network.SourceGrid

namespace Network.Source
open Set Filter MeasureTheory
open scoped _root_.Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}

private theorem grid_two_power_refine {x : ℝ} (n m : ℕ) :
    (2:ℤ)^m * ⌊(2:ℝ)^n*x⌋ ≤ ⌊(2:ℝ)^(n+m)*x⌋ ∧
      ⌊(2:ℝ)^(n+m)*x⌋ < (2:ℤ)^m * (⌊(2:ℝ)^n*x⌋+1) := by
  constructor
  · apply Int.le_floor.mpr
    push_cast
    simpa [pow_add,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (Int.floor_le ((2:ℝ)^n*x)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)
  · apply Int.floor_lt.mpr
    push_cast
    simpa [pow_add,mul_assoc,mul_left_comm,mul_comm] using
      mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((2:ℝ)^n*x)) (pow_pos (by norm_num : (0:ℝ) < 2) m)

theorem dyadic_window_bounds (hc : IsCompact K) (hμ : μ Kᶜ = 0) (n m : ℕ) :
    0 ≤ gridEntropy μ ((2:ℝ)^(n+m)) - gridEntropy μ ((2:ℝ)^n) ∧
      gridEntropy μ ((2:ℝ)^(n+m)) - gridEntropy μ ((2:ℝ)^n) ≤ m := by
  classical
  obtain ⟨U,f,hf,he,hgrid⟩ := grid_model hc hμ (t := (2:ℝ)^n) (by positivity)
  obtain ⟨W,g,hg,hg',hgrid'⟩ := grid_model hc hμ (t := (2:ℝ)^(n+m)) (by positivity)
  have hae : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  have hp : (0:ℤ) < 2^m := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hgrid,hgrid']
  constructor
  · rw [sub_nonneg]
    let z (i : ↥W) := if h : ∃ x ∈ K, g x = i then f h.choose else f 0
    have hz : ∀ᵐ x ∂μ, z (g x) = f x := by
      filter_upwards [hae] with x hx
      have he' : ∃ y ∈ K, g y = g x := ⟨x,hx,rfl⟩
      unfold z
      rw [dite_eq_left he']
      have hy := he'.choose_spec
      have hEq : ⌊(2:ℝ)^(n+m)*he'.choose⌋ = ⌊(2:ℝ)^(n+m)*x⌋ :=
        (hg' _ hy.1).symm.trans ((congrArg Subtype.val hy.2).trans (hg' x hx))
      have h₁ := grid_two_power_refine (x := he'.choose) n m
      have h₂ := grid_two_power_refine (x := x) n m
      rw [hEq] at h₁
      apply Subtype.ext
      rw [he _ hy.1,he x hx]
      apply le_antisymm
      · apply Int.le_of_lt_add_one
        apply (mul_lt_mul_iff_right₀ hp).mp
        exact h₁.1.trans_lt h₂.2
      · apply Int.le_of_lt_add_one
        apply (mul_lt_mul_iff_right₀ hp).mp
        exact h₂.1.trans_lt h₁.2
    exact div_le_div_of_nonneg_right (entropy_map hg z hz) hlog.le
  · have hC : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have hcov (i : ↥U) : ∃ T : Finset ↥W, (T.card:ℝ) ≤ (2:ℝ)^m ∧
        ∀ x ∈ K, f x = i → g x ∈ T := by
      let I := Finset.Ico ((2:ℤ)^m*i.val) ((2:ℤ)^m*(i.val+1))
      let T := Finset.univ.filter fun j : ↥W => j.val ∈ I
      have hI : (I.card:ℝ) = (2:ℝ)^m := by
        rw [show I = Finset.Ico ((2:ℤ)^m*i.val) (((2:ℤ)^m*i.val)+(2:ℤ)^m) by dsimp only [I]; rw [mul_add,mul_one],
          Int.card_Ico]
        simp only [add_sub_cancel_left]
        rw [show Int.toNat ((2:ℤ)^m) = 2^m by norm_cast, Nat.cast_pow, Nat.cast_ofNat]
      refine ⟨T,(Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val
        (fun _ hj => (Finset.mem_filter.mp hj).2) Subtype.val_injective.injOn)).trans_eq hI,?_⟩
      intro x hx hxi
      have hEq : ⌊(2:ℝ)^n*x⌋ = i.val := (he x hx).symm.trans (congrArg Subtype.val hxi)
      have hh := grid_two_power_refine (x := x) n m
      rw [hEq] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_Ico.mpr ((hg' x hx).symm ▸ hh)⟩
    have h := entropy_overlap hae hg hf hC hcov
    rw [Real.log_pow] at h
    rw [← sub_div,div_le_iff₀ hlog]
    linarith

noncomputable def dyadicWindowEntropy (μ : Measure ℝ) (n m : ℕ) : ℝ :=
  gridEntropy μ ((2:ℝ)^(n+m)) - gridEntropy μ ((2:ℝ)^n)

noncomputable def maximalDyadicEntropy (μ : Measure ℝ) (m : ℕ) : ℝ :=
  ⨆ n, dyadicWindowEntropy μ n m

theorem dyadic_deficit_windows (hc : IsCompact K) (hμ : μ Kᶜ = 0)
    (h : Tendsto (fun m : ℕ => maximalDyadicEntropy μ m / m) atTop (𝓝 1)) :
    ∀ m : ℕ, ∀ ε > (0:ℝ), ∃ n, (m:ℝ) - dyadicWindowEntropy μ n m < ε := by
  have hb (m : ℕ) : BddAbove (range (fun n => dyadicWindowEntropy μ n m)) :=
    ⟨m,forall_mem_range.mpr fun n => (dyadic_window_bounds hc hμ n m).2⟩
  have hlo (m : ℕ) : 0 ≤ maximalDyadicEntropy μ m :=
    (dyadic_window_bounds hc hμ 0 m).1.trans (le_ciSup (hb m) 0)
  have hu (m : ℕ) : maximalDyadicEntropy μ m ≤ m :=
    ciSup_le fun n => (dyadic_window_bounds hc hμ n m).2
  have hsa : Subadditive (maximalDyadicEntropy μ) := by
    intro m k
    apply ciSup_le
    intro n
    have he : dyadicWindowEntropy μ n (m+k) =
        dyadicWindowEntropy μ n m + dyadicWindowEntropy μ (n+m) k := by
      unfold dyadicWindowEntropy
      rw [← Nat.add_assoc]
      ring
    rw [he]
    exact add_le_add (le_ciSup (hb m) n) (le_ciSup (hb k) (n+m))
  have hbelow : BddBelow (range (fun m : ℕ => maximalDyadicEntropy μ m / m)) :=
    ⟨0,forall_mem_range.mpr fun m => div_nonneg (hlo m) (Nat.cast_nonneg _)⟩
  have h1 : hsa.lim = 1 := tendsto_nhds_unique (hsa.tendsto_lim hbelow) h
  intro m ε hε
  have heq : maximalDyadicEntropy μ m = m := by
    apply le_antisymm (hu m)
    by_cases hm : m = 0
    · simpa [hm] using hlo m
    · have hh := hsa.lim_le_div hbelow hm
      rw [h1,le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)),one_mul] at hh
      exact hh
  have hlt : (m:ℝ)-ε < maximalDyadicEntropy μ m := by rw [heq]; linarith
  obtain ⟨n,hn⟩ := lt_ciSup_iff (hb m) |>.mp hlt
  exact ⟨n,by linarith⟩

#print axioms Network.Source.dyadic_deficit_windows
end Network.Source
