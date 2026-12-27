import Network.Digits

namespace Network

open Set Filter
open scoped _root_.Topology

/-- A scalar source presentation at a fixed scale, expressed by cylinder diameters
    and the separation of distinct prefixes. Labels are used only on the support. -/
structure SourceDigits (K : Set ℝ) (p : ℕ) (ρ : ℝ) where
  tag : ℝ → Stream p
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  C_nonneg : 0 ≤ C
  upper : ∀ x ∈ K, ∀ y ∈ K, ∀ j, SamePrefix (tag x) (tag y) j →
    dist x y ≤ C * ρ ^ j
  lower : ∀ x ∈ K, ∀ y ∈ K, ∀ j, tag x j ≠ tag y j →
    c * ρ ^ j ≤ dist x y

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

theorem realize_from_port_bounds {K : Set ℝ} (Y : Source d → Values d b G)
    (L : Fin n → NNReal)
    (hY : ∀ x, Supported K x → ∀ v i (hv : G.demand v = some i), Y x v = wanted G hv x)
    (hL : ∀ v x y, Supported K x → Supported K y →
      dist (Y x v) (Y y v) ≤ (L v : ℝ) * dist (ports G v x (Y x)) (ports G v y (Y y))) :
    ∃ f : Analog G d b, Exact G K f ∧ Gains G L f := by
  classical
  let X := {x : Source d // Supported K x}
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
  have he (v : Fin n) : LipschitzOnWith (L v) (g v) (range (P v)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hg, hg]
    exact hL v x.val y.val x.property y.property
  choose f hf heq using fun v => (he v).extend_pi
  have hrun (x : X) (v : Fin n) : run G f x.val v = Y x.val v := by
    apply run_unique
    intro w
    exact (hg w x).symm.trans ((heq w) (mem_range_self x))
  exact ⟨f, fun x hx v i hv => (hrun ⟨x, hx⟩ v).trans (hY x hx v i hv), hf⟩

noncomputable def digitRun {K : Set ℝ} {p M : ℕ} {ρ : ℝ}
    (T : SourceDigits K p ρ) (f : Discrete G d b p M) (x : Source d) (v : Fin n) :
    Block (outputDim G d b v) :=
  if h : G.demand v = none then
    fun k => digitValue (p := M) ρ fun j => Fin.cast (by simp [outputBase, h])
      (run G f (fun i l => T.tag (x i l) j) v k)
  else
    wanted G (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) x

theorem wanted_unique {v : Fin n} {i j : Fin s}
    (hi : G.demand v = some i) (hj : G.demand v = some j) (x : Source d) :
    wanted G (b := b) hi x = wanted G hj x := by
  have he := Option.some.inj (hi.symm.trans hj)
  subst j
  rfl

theorem digitRun_terminal {K : Set ℝ} {p M : ℕ} {ρ : ℝ}
    (T : SourceDigits K p ρ) (f : Discrete G d b p M) (x : Source d) {v : Fin n}
    {i : Fin s} (hv : G.demand v = some i) : digitRun G T f x v = wanted G hv x := by
  unfold digitRun
  rw [dite_eq_right (by simp [hv] : G.demand v ≠ none)]
  exact wanted_unique G _ hv x

set_option maxHeartbeats 1300000 in
/-- Lift one finite zero-error discrete diagram by running it independently at each
    digit level. All continuous maps, including the demanded terminal outputs, use
    the same uniform sup gain, which depends on the scalar geometry and alphabets. -/
theorem discrete_to_analog {K : Set ℝ} {p M : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hM : ((M : ℝ) / (1 - ρ)) * ρ ≤ 1 / 2)
    (T : SourceDigits K p ρ) (f : Discrete G d b p M) (hf : ZeroError G f) :
    ∃ g : Analog G d b, Exact G K g ∧
      Gains G (fun _ => Real.toNNReal (max T.C ((M : ℝ) / (1 - ρ)) / min T.c (1 / 2))) g := by
  classical
  let Y := digitRun G T f
  let C := max T.C ((M : ℝ) / (1 - ρ))
  let c := min T.c (1 / 2)
  have hc : 0 < c := lt_min T.c_pos (by norm_num)
  have hC : 0 ≤ C := T.C_nonneg.trans (le_max_left _ _)
  apply realize_from_port_bounds G Y (fun _ => Real.toNNReal (C / c))
    (fun x _ _ _ h => digitRun_terminal G T f x h)
  intro v x y hx hy
  let A (z : Source d) (j : ℕ) (i : Fin s) (k : Fin (d i)) := T.tag (z i k) j
  let W (z : Source d) (j : ℕ) := run G f (A z j)
  let D (z : Source d) (j : ℕ) := ports G v (A z j) (W z j)
  let Δ := dist (ports G v x (Y x)) (ports G v y (Y y))
  have hout (j : ℕ) (h : ∀ l < j, D x l = D y l) :
      dist (Y x v) (Y y v) ≤ C * ρ ^ j := by
    have hw (l : ℕ) (hl : l < j) : W x l v = W y l v := by
      change run G f (A x l) v = run G f (A y l) v
      rw [run_ports, run_ports]
      exact congrArg (f v) (h l hl)
    apply (dist_pi_le_iff (mul_nonneg hC (pow_nonneg hρ.le _))).2
    intro k
    by_cases hv : G.demand v = none
    · have hh : SamePrefix
          (fun l => Fin.cast (by simp [outputBase, hv]) (W x l v k) : Stream M)
          (fun l => Fin.cast (by simp [outputBase, hv]) (W y l v k)) j :=
        fun l hl => congrArg (fun z => Fin.cast (by simp [outputBase, hv]) (z k)) (hw l hl)
      simp only [Y, digitRun, dite_eq_left hv]
      exact (digit_prefix_upper hρ.le hρ₁ hh).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hv
      rw [show Y x v = wanted G hi x from digitRun_terminal G T f x hi,
        show Y y v = wanted G hi y from digitRun_terminal G T f y hi]
      let k' := Fin.cast (m := d i) (by simp [outputDim, hi]) k
      have htags : SamePrefix (T.tag (x i k')) (T.tag (y i k')) j := by
        intro l hl
        have hrecover := hw l hl
        change run G f (A x l) v = run G f (A y l) v at hrecover
        rw [hf (A x l) v i hi, hf (A y l) v i hi] at hrecover
        exact Fin.cast_injective _ (congrFun hrecover k)
      exact (T.upper _ (hx i k') _ (hy i k') j htags).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.le _))
  have hin (j : ℕ) (hΔ : Δ < c * ρ ^ j) : D x j = D y j := by
    apply Prod.ext
    · funext i k
      by_contra hne
      have hsmall : dist (x i k) (y i k) ≤ Δ := calc
        _ ≤ dist (x i) (y i) := dist_le_pi_dist _ _ _
        _ ≤ dist (ports G v x (Y x)).1 (ports G v y (Y y)).1 := dist_le_pi_dist _ _ _
        _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_left _ _
      have hbig := T.lower _ (hx i k) _ (hy i k) j hne
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg hρ.le _)).trans (hbig.trans hsmall))) hΔ
    · funext w k
      have hv := G.incomingWire v w w.property
      by_contra hne
      have hsmall : dist (Y x w k) (Y y w k) ≤ Δ := calc
        _ ≤ dist (Y x w) (Y y w) := dist_le_pi_dist _ _ _
        _ ≤ dist (ports G v x (Y x)).2 (ports G v y (Y y)).2 := dist_le_pi_dist _ _ _
        _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _
      have hlabel :
          (fun l => Fin.cast (by simp [outputBase, hv]) (W x l w k) : Stream M) j ≠
          (fun l => Fin.cast (by simp [outputBase, hv]) (W y l w k) : Stream M) j :=
        fun h => hne (Fin.cast_injective _ h)
      have hbig := digit_disagreement_lower hρ hρ₁ hM
        (x := fun l => Fin.cast (by simp [outputBase, hv]) (W x l w k))
        (y := fun l => Fin.cast (by simp [outputBase, hv]) (W y l w k)) (j := j) hlabel
      dsimp only [Y, digitRun] at hsmall
      rw [dite_eq_left hv, dite_eq_left hv] at hsmall
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (min_le_right _ _)
        (pow_nonneg hρ.le _)).trans (hbig.trans hsmall))) hΔ
  change dist (Y x v) (Y y v) ≤ (Real.toNNReal (C / c) : ℝ) * Δ
  rw [Real.coe_toNNReal _ (div_nonneg hC hc.le)]
  by_cases h : ∃ j, D x j ≠ D y j
  · let j := Nat.find h
    have h₁ : ∀ l < j, D x l = D y l := fun l hl => not_not.mp (Nat.find_min h hl)
    have h₂ : c * ρ ^ j ≤ Δ := le_of_not_gt fun hh => Nat.find_spec h (hin j hh)
    calc
      _ ≤ C * ρ ^ j := hout j h₁
      _ = (C / c) * (c * ρ ^ j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_nonneg hC hc.le)
  · have h₀ : dist (Y x v) (Y y v) ≤ 0 := by
      have ht : Tendsto (fun j : ℕ => C * ρ ^ j) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).const_mul C
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      exact fun j => hout j fun l _ => not_not.mp (fun hl => h ⟨l, hl⟩)
    exact h₀.trans (mul_nonneg (div_nonneg hC hc.le) dist_nonneg)

/-- The concrete uniformly separated scalar support defined by base-`ρ` digits. -/
noncomputable def digitSupport (p : ℕ) (ρ : ℝ) : Set ℝ :=
  range (digitValue (p := p) ρ)

theorem digitValue_injective {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : ((p : ℝ) / (1 - ρ)) * ρ ≤ 1 / 2) :
    Function.Injective (digitValue (p := p) ρ) := by
  intro x y h
  funext j
  by_contra hneq
  have hh := digit_disagreement_lower hρ hρ₁ hp hneq
  rw [h, dist_self] at hh
  exact (not_lt_of_ge hh) (by positivity)

noncomputable def sourceDigitsOfDigitSupport {p : ℕ} [NeZero p] {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : ((p : ℝ) / (1 - ρ)) * ρ ≤ 1 / 2) :
    SourceDigits (digitSupport p ρ) p ρ := by
  classical
  let tag (x : ℝ) : Stream p := if h : x ∈ digitSupport p ρ then Classical.choose h else fun _ => 0
  have htag (x : ℝ) (hx : x ∈ digitSupport p ρ) : digitValue ρ (tag x) = x := by
    exact (congrArg (digitValue ρ) (dite_eq_left hx)).trans (Classical.choose_spec hx)
  refine ⟨tag, 1/2, (p : ℝ)/(1-ρ), by norm_num, by positivity, ?_, ?_⟩
  · intro x hx y hy j h
    rw [← htag x hx, ← htag y hy]
    exact digit_prefix_upper hρ.le hρ₁ h
  · intro x hx y hy j h
    rw [← htag x hx, ← htag y hy]
    exact digit_disagreement_lower hρ hρ₁ hp h

#print axioms Network.discrete_to_analog
#print axioms Network.sourceDigitsOfDigitSupport

end Network
