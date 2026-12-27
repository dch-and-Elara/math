import Network.SlidingRadix

namespace Network

open Filter MeasureTheory Set
open scoped ENNReal _root_.Topology

variable {s n : ℕ} (G : Topology s n) {K : Set ℝ} (T : SeparatedPartitions K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem chunkRisk_tendsto (m : ℕ) (a : ℕ → Fin s → ℕ)
    (ha : ∀ i, (∀ j, a j i = 0) ∨ Tendsto (fun j => a j i) atTop atTop) :
    Tendsto (fun j => chunkRisk T m 1 (a j)) atTop (𝓝 0) := by
  have hi (i : Fin s) : Tendsto (fun j => (4 : ℝ) * (T.branching^m : ℕ) /
      ((a j i : ℝ) * (1 : ℝ)^2)) atTop (𝓝 0) := by
    rcases ha i with h|h
    · simp [h]
    · have ht : Tendsto (fun j => (a j i : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp h
      simpa using ht.const_div_atTop ((4 : ℝ) * (T.branching^m : ℕ))
  simpa only [chunkRisk, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => hi i)

theorem vanishing_horizon (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun j : ℕ => ((j+1 : ℕ) : ℝ)*e (φ j)) atTop (𝓝 0) := by
  have h (j : ℕ) : ∃ i : ℕ, j ≤ i ∧ |((j+1 : ℕ) : ℝ)*e i| ≤ 1 / ((j : ℝ)+1) := by
    have ht : Tendsto (fun i => |((j+1 : ℕ) : ℝ)*e i|) atTop (𝓝 0) := by
      simpa using (he.const_mul ((j+1 : ℕ) : ℝ)).abs
    obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop j).and (ht.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((j : ℝ)+1))))).exists
    exact ⟨i,hi,hi'.le⟩
  choose φ hφ hφ' using h
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq, sub_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) hφ' tendsto_one_div_add_atTop_nhds_zero_nat

/-- First take a sequence along which the number of transmitted chunks grows
    slowly relative to the reciprocal per-chunk error. All codes on that
    sequence share the same ambient Lipschitz bounds. -/
theorem schedules_to_robust (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {m M : ℕ} (hρ₁ : T.lambda^m < 1) (hM : (M / (1 - T.lambda^m) : ℝ) * T.lambda^m ≤ 1/2)
    (d a : ℕ → Fin s → ℕ) (b c : ℕ → Fin n → ℕ) (N : ℕ → ℝ) (ε : ℕ → ℝ)
    (f : ∀ j, Discrete G (d j) (b j) 2 2)
    (S : ∀ j, ChunkSchedule G (f j) T μ (a j) m (ε j))
    (hw : ∀ j v, G.demand v = none → 2^b j v ≤ M^c j v)
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    {u : Rate G} (hu : Tendsto (fun j => normalized G (a j) (c j) (N j)) atTop (𝓝 u)) :
    u ∈ RobustLimits G μ := by
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hr : ∀ x ∈ K, |x| ≤ R := by simpa only [Real.norm_eq_abs] using hbound
  obtain ⟨φ,hφ,heφ⟩ := vanishing_horizon ε he
  choose F hF hE using fun j =>
    schedule_mse (S (φ j)) j hK hμ hR.le hr hρ₁ hM (hw (φ j))
  exact ⟨a ∘ φ,c ∘ φ,N ∘ φ,fun _ => streamGain T m M R,F,fun j => hN _,ht.comp hφ,hF,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (scheduleBound_tendsto G T m hρ₁ R (ε ∘ φ) heφ) (fun _ => zero_le) hE,hu.comp hφ⟩

theorem scaled_slot_tendsto {N x y : ℕ → ℝ} {k v u : ℝ} (hk : 0 < k) (hv : 0 < v)
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hx : Tendsto (fun j => x j / N j) atTop (𝓝 u))
    (hy : ∀ j, |y j - x j / (v*k)| ≤ 1) :
    Tendsto (fun j => y j / (N j / k)) atTop (𝓝 (v⁻¹ * u)) := by
  have hz : Tendsto (fun j => y j / (N j / k) - v⁻¹ * (x j / N j)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      ((ht.atTop_div_const hk).const_div_atTop 1)
    rw [Real.dist_eq, sub_zero, show y j / (N j / k) - v⁻¹ * (x j / N j) =
        (y j - x j / (v*k)) / (N j/k) by field_simp [hN j], abs_div,
      abs_of_pos (div_pos (hN j) hk)]
    exact div_le_div_of_nonneg_right (hy j) (div_pos (hN j) hk).le
  simpa only [sub_add_cancel, zero_add] using hz.add (hx.const_mul v⁻¹)

/-- Zero limiting groups can be omitted on the analog side. This prevents
    any LLN requirement for a bounded number of spatial samples. -/
noncomputable def spatialWidth (v k u : ℝ) (d : ℕ) : ℕ :=
  if u = 0 then 0 else ⌊(d : ℝ)/(v*k)⌋₊

theorem spatialWidth_le {v k : ℝ} (hv : 0 < v) (hk : 0 < k) (u : ℝ) (d : ℕ) :
    (spatialWidth v k u d : ℝ) ≤ d/(v*k) := by
  unfold spatialWidth
  split
  · simp only [Nat.cast_zero]; positivity
  · exact Nat.floor_le (by positivity)

theorem spatialWidth_limit {N : ℕ → ℝ} {d : ℕ → ℕ} {k v u : ℝ} (hk : 0 < k) (hv : 0 < v)
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ) / N j) atTop (𝓝 u)) :
    ((∀ j, spatialWidth v k u (d j) = 0) ∨
      Tendsto (fun j => spatialWidth v k u (d j)) atTop atTop) ∧
    Tendsto (fun j => (spatialWidth v k u (d j) : ℝ) / (N j / k)) atTop (𝓝 (v⁻¹ * u)) := by
  by_cases hu : u = 0
  · simp [spatialWidth,hu]
  have hu' : 0 < u := lt_of_le_of_ne (ge_of_tendsto hd
    (Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)) (Ne.symm hu)
  have hd' : Tendsto (fun j => (d j : ℝ)) atTop atTop := by
    apply (hd.pos_mul_atTop hu' ht).congr
    exact fun j => div_mul_cancel₀ _ (hN j).ne'
  simp only [spatialWidth,ite_eq_right hu]
  exact ⟨Or.inr (tendsto_nat_floor_atTop.comp (hd'.atTop_div_const (mul_pos hv hk))),
    scaled_slot_tendsto hk hv hN ht hd (fun _ => Nat.abs_floor_sub_le (by positivity))⟩

#print axioms Network.schedules_to_robust
#print axioms Network.scaled_slot_tendsto

end Network
