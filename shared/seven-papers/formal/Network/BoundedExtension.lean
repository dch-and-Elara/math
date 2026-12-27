import Network.ChunkSchedule

namespace Network

open Set Filter
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Interpolate only on the accepted inputs. Clipping is needed at the
    terminals to control the complement of that set. -/
theorem realize_bounded_on (P₀ : Source d → Prop) (Y : Source d → Values d b G)
    (L : NNReal) {R : ℝ} (hR : 0 ≤ R)
    (hY : ∀ x, P₀ x → ∀ v : DemandGate G, ∀ k, |Y x v k| ≤ R)
    (hL : ∀ v x y, P₀ x → P₀ y →
      dist (Y x v) (Y y v) ≤ (L : ℝ) * dist (ports G v x (Y x)) (ports G v y (Y y))) :
    ∃ f : Analog G d b, Gains G (fun _ => L) f ∧ (∀ x, P₀ x → run G f x = Y x) ∧
      ∀ x, ∀ v : DemandGate G, ∀ k, |run G f x v k| ≤ R := by
  classical
  let X := {x : Source d // P₀ x}
  let P (v : Fin n) (x : X) := ports G v x.val (Y x.val)
  let g (v : Fin n) (z : Inputs G (fun i => Block (d i))
      (fun w => Block (outputDim G d b w)) v) :=
    if h : z ∈ range (P v) then Y (Classical.choose h).val v else 0
  have hg (v : Fin n) (x : X) : g v (P v x) = Y x.val v := by
    let h : P v x ∈ range (P v) := mem_range_self x
    have hc : P v (Classical.choose h) = P v x := Classical.choose_spec h
    unfold g
    rw [dite_eq_left h]
    apply dist_le_zero.mp
    simpa [P, hc] using (hL v (Classical.choose h).val x.val
      (Classical.choose h).property x.property)
  have he (v : Fin n) : LipschitzOnWith L (g v) (range (P v)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hg, hg]
    exact hL v x.val y.val x.property y.property
  choose f hf heq using fun v => (he v).extend_pi
  let F : Analog G d b := fun v z k =>
    if (G.demand v).isSome then max (-R) (min R (f v z k)) else f v z k
  refine ⟨F, ?_, ?_, ?_⟩
  · intro v
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
    intro k
    have hk : LipschitzWith L (fun z => f v z k) := LipschitzWith.of_dist_le_mul fun x y =>
      (dist_le_pi_dist _ _ k).trans ((hf v).dist_le_mul x y)
    by_cases hv : (G.demand v).isSome
    · simp only [F, ite_eq_left hv]
      exact ((hk.const_min R).const_max (-R)).dist_le_mul x y
    · simp only [F, ite_eq_right hv]
      exact hk.dist_le_mul x y
  · intro x hx
    funext v
    apply run_unique
    intro w
    have hfw : f w (ports G w x (Y x)) = Y x w :=
      ((heq w) (mem_range_self (⟨x,hx⟩ : X))).symm.trans (hg w ⟨x,hx⟩)
    funext k
    simp only [F,hfw]
    split
    · rename_i hw
      have h := abs_le.mp (hY x hx ⟨w,hw⟩ k)
      rw [min_eq_right h.2, max_eq_right h.1]
    · rfl
  · intro x v k
    rw [run_ports]
    simp only [F, ite_eq_left v.property, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

variable {K : Set ℝ} (T : SeparatedPartitions K)

noncomputable def cellWitness (l : ℕ) (i : Fin (T.size l)) : ℝ := by
  classical
  exact if h : ∃ z ∈ K, T.label l z = i then Classical.choose h else 0

theorem cellWitness_spec {x : ℝ} (hx : x ∈ K) (l : ℕ) :
    cellWitness T l (T.label l x) ∈ K ∧
      T.label l (cellWitness T l (T.label l x)) = T.label l x := by
  have h : ∃ z ∈ K, T.label l z = T.label l x := ⟨x,hx,rfl⟩
  rw [cellWitness, dite_eq_left h]
  exact Classical.choose_spec h

theorem cellWitness_prefix {x : ℝ} (hx : x ∈ K) {j l : ℕ} (hj : j ≤ l) :
    T.label j (cellWitness T l (T.label l x)) = T.label j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hs := cellWitness_spec T hx (j+k)
  exact (partition_ancestor_on_support T j k hs.1).symm.trans
    ((congrArg (partitionAncestor T j k) hs.2).trans (partition_ancestor_on_support T j k hx))

theorem prefix_lipschitz {D : Type} {ρ c C Δ z : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hc : 0 < c) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (x y : ℕ → D) (hout : ∀ j, (∀ l < j, x l = y l) → z ≤ C * ρ ^ j)
    (hin : ∀ j, Δ < c * ρ ^ j → x j = y j) :
    z ≤ (C / c) * Δ := by
  classical
  by_cases h : ∃ j, x j ≠ y j
  · let j := Nat.find h
    have h₁ : ∀ l < j, x l = y l := fun l hl => not_not.mp (Nat.find_min h hl)
    have h₂ : c * ρ ^ j ≤ Δ := le_of_not_gt fun hh => Nat.find_spec h (hin j hh)
    calc
      _ ≤ C * ρ ^ j := hout j h₁
      _ = (C / c) * (c * ρ ^ j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_nonneg hC hc.le)
  · have ht : Tendsto (fun j : ℕ => C * ρ ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).const_mul C
    have hz : z ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      fun j => hout j fun l _ => not_not.mp (fun hl => h ⟨l, hl⟩)
    exact hz.trans (mul_nonneg (div_nonneg hC hc.le) hΔ)

#print axioms Network.realize_bounded_on
#print axioms Network.cellWitness_prefix

end Network
