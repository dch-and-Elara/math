import Network.SourceVectorTree
import Network.SourceVectorModel

namespace Network.VectorSource
open Set Filter
open scoped _root_.Topology
variable {m s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

def wireIdx {v : Fin n} (h : G.demand v = none) :
    Fin (outputDim G (wide m d) b v) → Fin (outputDim G d b v) :=
  Fin.cast (by simp [outputDim,h])

noncomputable def digitRun {K : Set (Block m)} {p M : ℕ} {ρ : ℝ}
    (T : SourceDigits K p ρ) (f : Discrete G d b p M) (x : Source (wide m d)) (v : Fin n) :
    Block (outputDim G (wide m d) b v) :=
  if h : G.demand v = none then
    fun k => digitValue (p := M) ρ fun j => Fin.cast (by simp [outputBase, h])
      (run G f (fun i l => T.tag (symbol (x i) l) j) v (wireIdx G h k))
  else
    wanted G (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) x

theorem digitRun_terminal {K : Set (Block m)} {p M : ℕ} {ρ : ℝ}
    (T : SourceDigits K p ρ) (f : Discrete G d b p M) (x : Source (wide m d)) {v : Fin n}
    {i : Fin s} (hv : G.demand v = some i) : digitRun G T f x v = wanted G hv x := by
  unfold digitRun
  rw [dite_eq_right (by simp [hv] : G.demand v ≠ none)]
  exact wanted_unique G _ hv x

set_option maxHeartbeats 1300000 in
/-- Lift one finite zero-error discrete diagram by running it independently at each
    digit level. All continuous maps, including the demanded terminal outputs, use
    the same uniform sup gain, which depends on the vector geometry and alphabets. -/
theorem discrete_to_analog {K : Set (Block m)} {p M : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hM : ((M : ℝ) / (1 - ρ)) * ρ ≤ 1 / 2)
    (T : SourceDigits K p ρ) (f : Discrete G d b p M) (hf : ZeroError G f) :
    ∃ g : Analog G (wide m d) b, Exact G K g ∧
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
  let A (z : Source (wide m d)) (j : ℕ) (i : Fin s) (k : Fin (d i)) := T.tag (symbol (z i) k) j
  let W (z : Source (wide m d)) (j : ℕ) := run G f (A z j)
  let D (z : Source (wide m d)) (j : ℕ) := ports G v (A z j) (W z j)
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
          (fun l => Fin.cast (by simp [outputBase, hv]) (W x l v (wireIdx G hv k)) : Stream M)
          (fun l => Fin.cast (by simp [outputBase, hv]) (W y l v (wireIdx G hv k))) j :=
        fun l hl => congrArg (fun z => Fin.cast (by simp [outputBase, hv]) (z (wireIdx G hv k))) (hw l hl)
      simp only [Y, digitRun, dite_eq_left hv]
      exact (digit_prefix_upper hρ.le hρ₁ hh).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hv
      rw [show Y x v = wanted G hi x from digitRun_terminal G T f x hi,
        show Y y v = wanted G hi y from digitRun_terminal G T f y hi]
      let z := Fin.cast (m := d i*m) (by simp [outputDim, hi,wide]) k
      let j' := (finProdFinEquiv.symm z : Fin (d i) × Fin m)
      have htags : SamePrefix (T.tag (symbol (x i) j'.1)) (T.tag (symbol (y i) j'.1)) j := by
        intro l hl
        have hrecover := hw l hl
        change run G f (A x l) v = run G f (A y l) v at hrecover
        rw [hf (A x l) v i hi, hf (A y l) v i hi] at hrecover
        have hh := congrArg (demandLabels G hi) hrecover
        rw [demandLabels_wanted,demandLabels_wanted] at hh
        exact congrFun hh j'.1
      have hd := (dist_le_pi_dist _ _ j'.2).trans
        ((T.upper _ (hx i j'.1) _ (hy i j'.1) j htags).trans
          (mul_le_mul_of_nonneg_right (show T.C ≤ C from le_max_left _ _) (pow_nonneg hρ.le _)))
      change dist (x i z) (y i z) ≤ _
      simpa only [symbol,j',Prod.mk.eta,Equiv.apply_symm_apply] using hd
  have hin (j : ℕ) (hΔ : Δ < c * ρ ^ j) : D x j = D y j := by
    apply Prod.ext
    · funext i k
      by_contra hne
      have hsmall : dist (symbol (m := m) (x i) k) (symbol (y i) k) ≤ Δ := calc
        _ ≤ dist (x i) (y i) := (dist_pi_le_iff dist_nonneg).mpr fun _ => dist_le_pi_dist _ _ _
        _ ≤ dist (ports G v x (Y x)).1 (ports G v y (Y y)).1 := dist_le_pi_dist _ _ _
        _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_left _ _
      have hbig := T.lower _ (hx i k) _ (hy i k) j hne
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg hρ.le _)).trans (hbig.trans hsmall))) hΔ
    · funext w k
      have hv := G.incomingWire v w w.property
      by_contra hne
      let k' := Fin.cast (m := outputDim G (wide m d) b w)
        (by simp [outputDim,hv]) k
      have he : wireIdx G hv k' = k := by ext; rfl
      have hsmall : dist (Y x w k') (Y y w k') ≤ Δ := calc
        _ ≤ dist (Y x w) (Y y w) := dist_le_pi_dist _ _ _
        _ ≤ dist (ports G v x (Y x)).2 (ports G v y (Y y)).2 := dist_le_pi_dist _ _ _
        _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _
      have hlabel :
          (fun l => Fin.cast (by simp [outputBase, hv]) (W x l w (wireIdx G hv k')) : Stream M) j ≠
          (fun l => Fin.cast (by simp [outputBase, hv]) (W y l w (wireIdx G hv k')) : Stream M) j :=
        fun h => hne (by have hh := Fin.cast_injective _ h; rwa [he] at hh)
      have hbig := digit_disagreement_lower hρ hρ₁ hM
        (x := fun l => Fin.cast (by simp [outputBase, hv]) (W x l w (wireIdx G hv k')))
        (y := fun l => Fin.cast (by simp [outputBase, hv]) (W y l w (wireIdx G hv k'))) (j := j) hlabel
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

#print axioms Network.VectorSource.discrete_to_analog
end Network.VectorSource
