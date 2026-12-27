import Network.FormatEntropy
import Network.TypicalWords
import Network.BoundedExtension
import Network.FormatDAG

namespace Network

open Set MeasureTheory Filter Finset
open scoped _root_.Topology ENNReal NNReal

variable {s d b : ℕ} {S : SideInfo s}

/-- A depth-dependent source table. Padding may be chosen before each
    depth. The exceptional mass bound is independent of that depth. -/
theorem format_prefix_typical_table {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (B j d t : ℕ) [NeZero B] (hd : 0 < d)
    {δ r : ℝ} (hδ : 0 < δ)
    (hr : (formatPrefixEntropy μ B (j+1) - formatPrefixEntropy μ B j) * Real.log 2 + δ ≤ r)
    (hbits : Real.exp (d * r) ≤ (2 : ℝ)^t) :
    ∃ (code : (Fin d → Fin (B^(j+1))) → Digits 2 t) (Bad : Set (Block d)),
      MeasurableSet Bad ∧
      (Measure.pi (fun _ : Fin d => μ)).real Bad ≤ 4*B / (d*δ^2) ∧
      ∀ x y : Block d, (∀ k, x k ∈ Set.Icc 0 1) → (∀ k, y k ∈ Set.Icc 0 1) →
        x ∉ Bad → y ∉ Bad → wordLabel (formatPrefix B j) x = wordLabel (formatPrefix B j) y →
        code (wordLabel (formatPrefix B (j+1)) x) = code (wordLabel (formatPrefix B (j+1)) y) →
        wordLabel (formatPrefix B (j+1)) x = wordLabel (formatPrefix B (j+1)) y := by
  classical
  let A := formatPrefix B (j+1)
  let P := formatPrefixParent B j
  let p := atomMass μ A
  let Bad := {x : Block d | ¬ TypicalChild p P r (wordLabel A x)}
  have hr' : shannon p - shannon (marginalMass p P) + δ ≤ r := by
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    dsimp only [p, A, P]
    rw [formatPrefix_mass_parent μ hμ]
    simpa only [formatPrefixEntropy, shannonBits, ← sub_div, div_mul_cancel₀ _ hlog] using hr
  obtain ⟨code, hc⟩ := pack_typical_fibers p P (atomMass_nonneg _ _) hbits
  refine ⟨code, Bad, ?_, ?_, ?_⟩
  · exact measurable_wordLabel (formatPrefix_measurable B (j+1))
      (Set.toFinite {w | ¬ TypicalChild p P r w}).measurableSet
  · exact atypical_bound (formatPrefix_measurable B (j+1)) P (formatPrefix_branch B j) hδ hd hr'
  · intro x y hx hy hxb hyb hpre hcode
    apply hc _ _ (not_not.mp hxb) (not_not.mp hyb) _ hcode
    funext k
    exact (formatPrefix_parent B j (hx k)).trans
      ((congrFun hpre k).trans (formatPrefix_parent B j (hy k)).symm)

/-- The cumulative finite-level payload fits in fixed-latency wire slots
    whenever the asymptotic slope is below the slot budget. -/
theorem format_prefetch_latency (N : ℕ → ℕ) {cap rate C : ℝ} (hc : 0 < cap)
    (hr : rate ≤ cap) (hN : ∀ j : ℕ, (N j : ℝ) ≤ rate * j + C) :
    ∃ D : ℕ, ∀ j : ℕ, (N j : ℝ) ≤ cap * (j + D) := by
  refine ⟨⌈C / cap⌉₊, fun j => ?_⟩
  have hD : C ≤ cap * (⌈C/cap⌉₊ : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (Nat.le_ceil (C/cap))
  have hj := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg j)
  linarith [hN j]

/-- Realize clipped, Lipschitz receiver targets on an accepted subset
    while keeping the original Borel encoder. -/
theorem format_index_extend_on (send : (Fin s → Block d) → Block b) (L : NNReal)
    (U : Set (Fin s → Block d)) (Y : (Fin s → Block d) → Fin s → Block d)
    (hY : ∀ x ∈ U, ∀ i k, Y x i k ∈ Set.Icc 0 1)
    (hg : ∀ i x y, x ∈ U → y ∈ U → dist (Y x i) (Y y i) ≤ (L : ℝ) *
      dist (send x, fun j : S i => x j) (send y, fun j : S i => y j)) :
    ∃ f : IndexCode S d b ℝ ℝ, f.send = send ∧ DecoderGains f L ∧
      (∀ x ∈ U, ∀ i, f.decode i (send x, fun j => x j) = Y x i) ∧
      ∀ i z k, f.decode i z k ∈ Set.Icc 0 1 := by
  classical
  let X := {x : Fin s → Block d // x ∈ U}
  let ports (i : Fin s) (x : X) := (send x.val, fun j : S i => x.val j)
  let value (i : Fin s) (z : Block b × ((j : S i) → Block d)) :=
    if h : z ∈ Set.range (ports i) then Y h.choose.val i else 0
  have hval (i : Fin s) (x : X) : value i (ports i x) = Y x.val i := by
    let hx : ports i x ∈ Set.range (ports i) := mem_range_self x
    have hz := hx.choose_spec
    change (if h : ports i x ∈ Set.range (ports i) then Y h.choose.val i else 0) = _
    rw [dite_eq_left hx]
    apply dist_le_zero.mp
    have h := hg i hx.choose.val x.val hx.choose.property x.property
    change dist _ _ ≤ (L : ℝ) * dist (ports i hx.choose) (ports i x) at h
    simpa [hz] using h
  have hl (i : Fin s) : LipschitzOnWith L (value i) (Set.range (ports i)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [hval, hval]
    exact hg i x.val y.val x.property y.property
  choose ext hext heq using fun i => (hl i).extend_pi
  let f : IndexCode S d b ℝ ℝ :=
    ⟨send, fun i z k => max 0 (min 1 (ext i z k))⟩
  refine ⟨f, rfl, ?_, ?_, fun i z k => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
    intro k
    have hk : LipschitzWith L (fun z => ext i z k) :=
      LipschitzWith.of_dist_le_mul fun x y => (dist_le_pi_dist _ _ k).trans ((hext i).dist_le_mul x y)
    exact ((hk.const_min 1).const_max 0).dist_le_mul x y
  · intro x hx i
    funext k
    have he : ext i (ports i ⟨x, hx⟩) = Y x i :=
      ((heq i) (mem_range_self (⟨x,hx⟩ : X))).symm.trans (hval i ⟨x,hx⟩)
    have hy := hY x hx i k
    change max 0 (min 1 (ext i (ports i ⟨x,hx⟩) k)) = _
    rw [he, min_eq_right hy.2, max_eq_right hy.1]

#print axioms Network.format_prefix_typical_table
#print axioms Network.format_prefetch_latency
#print axioms Network.format_index_extend_on

end Network
