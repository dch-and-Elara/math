import Network.SourceFair

namespace Network.Cantor.Varying
open Set Filter MeasureTheory Finset
open scoped _root_.Topology ENNReal

/-- Independent fair binary choices on the two end subintervals, with one
    contraction per level shared by all parent intervals. -/
structure Profile where
  ratio : ℕ → ℝ
  pos : ∀ i, 0 < ratio i
  sep : ∀ i, ratio i < 1/2

namespace Profile
variable (P : Profile)

noncomputable def len (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, P.ratio i

theorem len_pos (n : ℕ) : 0 < P.len n := Finset.prod_pos fun i _ => P.pos i

@[simp] theorem len_zero : P.len 0 = 1 := by simp [len]

theorem len_succ (n : ℕ) : P.len (n+1) = P.len n * P.ratio n := Finset.prod_range_succ _ _

theorem len_le (n : ℕ) : P.len n ≤ (1/2:ℝ)^n := by
  unfold len
  have h : (∏ i ∈ Finset.range n, P.ratio i) ≤ ∏ _i ∈ Finset.range n, (1/2:ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => (P.pos i).le) (fun i _ => (P.sep i).le)
  simpa using h

noncomputable def weight (i : ℕ) : ℝ := P.len i * (1-P.ratio i)

theorem weight_pos (i : ℕ) : 0 < P.weight i := mul_pos (P.len_pos i) (by linarith [P.sep i])

theorem weight_le (i : ℕ) : P.weight i ≤ (1/2:ℝ)^i :=
  (mul_le_of_le_one_right (P.len_pos i).le (by linarith [P.pos i])).trans (P.len_le i)

noncomputable def point (x : Bits) := ∑' i, (x i : ℝ)*P.weight i

noncomputable def leftEnd (x : Bits) (n : ℕ) := ∑ i ∈ Finset.range n, (x i : ℝ)*P.weight i

theorem prefix_tendsto (x : Bits) : Tendsto (P.leftEnd x) atTop (𝓝 (P.point x)) := by
  have h : Summable (fun i => (x i : ℝ)*P.weight i) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
      (fun i => mul_nonneg (Nat.cast_nonneg _) (P.weight_pos i).le) (fun i =>
        (mul_le_of_le_one_left (P.weight_pos i).le
          (by exact_mod_cast (show (x i).val ≤ 1 by omega))).trans (P.weight_le i))
  exact h.hasSum.tendsto_sum_nat

theorem continuous_point : Continuous P.point := by
  apply continuous_tsum (f := fun (i : ℕ) (x : Bits) => (x i : ℝ)*P.weight i) _
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  · intro i x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.weight_pos i).le)]
    exact (mul_le_of_le_one_left (P.weight_pos i).le
      (by exact_mod_cast (show (x i).val ≤ 1 by omega))).trans (P.weight_le i)
  · intro i
    exact ((continuous_of_discreteTopology (f := fun i : Fin 2 => (i : ℝ))).comp
      (continuous_apply i)).mul_const _

theorem prefix_step (x : Bits) (n : ℕ) : P.leftEnd x (n+1) = P.leftEnd x n + (x n : ℝ)*P.weight n :=
  Finset.sum_range_succ _ _

theorem nested_prefix (x : Bits) {n m : ℕ} (h : n ≤ m) :
    P.leftEnd x n ≤ P.leftEnd x m ∧ P.leftEnd x m + P.len m ≤ P.leftEnd x n + P.len n := by
  induction m,h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m _ ih =>
    rw [P.prefix_step,P.len_succ]
    have hp : 0 ≤ (x m : ℝ)*P.weight m := mul_nonneg (Nat.cast_nonneg _) (P.weight_pos m).le
    have hq := mul_le_of_le_one_left (P.weight_pos m).le
      (show (x m : ℝ) ≤ 1 by exact_mod_cast (show (x m).val ≤ 1 by omega))
    have hw : P.weight m + P.len m*P.ratio m = P.len m := by unfold weight; ring
    exact ⟨by linarith [ih.1],by linarith [ih.2]⟩

theorem point_interval (x : Bits) (n : ℕ) :
    P.point x ∈ Set.Icc (P.leftEnd x n) (P.leftEnd x n + P.len n) := by
  have h := P.prefix_tendsto x
  have hlen : Tendsto P.len atTop (𝓝 0) := squeeze_zero (fun i => (P.len_pos i).le) P.len_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact ⟨ge_of_tendsto h ((eventually_ge_atTop n).mono fun _ hm => (P.nested_prefix x hm).1),
    le_of_tendsto (by simpa using h.add hlen)
      ((eventually_ge_atTop n).mono fun _ hm => (P.nested_prefix x hm).2)⟩

theorem prefix_eq {x y : Bits} {n : ℕ} (h : SamePrefix x y n) : P.leftEnd x n = P.leftEnd y n :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem separated {x y : Bits} {i : ℕ} (h : SamePrefix x y i) (hd : x i ≠ y i) :
    (1-2*P.ratio i)*P.len i ≤ dist (P.point x) (P.point y) := by
  have hel := P.prefix_eq h
  have hx := P.point_interval x (i+1)
  have hy := P.point_interval y (i+1)
  rw [P.prefix_step, P.len_succ] at hx hy
  have hd' : (x i).val ≠ (y i).val := fun he => hd (Fin.ext he)
  have hx' := (x i).isLt
  have hy' := (y i).isLt
  rcases (show (x i).val = 0 ∧ (y i).val = 1 ∨ (x i).val = 1 ∧ (y i).val = 0 by omega)
    with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [Real.dist_eq]
    apply le_trans _ (neg_le_abs _)
    rw [ha,Nat.cast_zero,zero_mul,add_zero] at hx
    rw [hb,Nat.cast_one,one_mul] at hy
    unfold weight at hy
    linarith [hx.2,hy.1]
  · rw [Real.dist_eq]
    apply le_trans _ (le_abs_self _)
    rw [hb,Nat.cast_zero,zero_mul,add_zero] at hy
    rw [ha,Nat.cast_one,one_mul] at hx
    unfold weight at hx
    linarith [hx.1,hy.2]

theorem injective_point : Function.Injective P.point := by
  intro x y he
  by_contra hd
  have hn : ∃ i, x i ≠ y i := by simpa [funext_iff] using hd
  let i := Nat.find hn
  have hh := P.separated (fun k hk => not_not.mp (Nat.find_min hn hk)) (Nat.find_spec hn)
  rw [he,dist_self] at hh
  exact (mul_pos (by linarith [P.sep i] : 0 < 1-2*P.ratio i) (P.len_pos i)).not_ge hh

noncomputable def law : Measure ℝ := (Measure.infinitePi (fun _ : ℕ => fair)).map P.point

instance : IsProbabilityMeasure P.law := by
  constructor
  rw [law,Measure.map_apply P.continuous_point.measurable MeasurableSet.univ]
  simp

noncomputable def carrier := Set.range P.point

theorem compact : IsCompact P.carrier := isCompact_range P.continuous_point

#print axioms Network.Cantor.Varying.Profile.injective_point
end Profile
end Network.Cantor.Varying
