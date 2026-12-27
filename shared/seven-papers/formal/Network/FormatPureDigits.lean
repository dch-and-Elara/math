import Network.FormatPureQuantize
import Network.DigitLift
import Network.IntervalDigits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Run one exact discrete diagram in each common digit slot. Raw digits
    need only a prefix diameter bound. A source output is Borel and bounded,
    and every subsequent gate uses only separated parent wires. -/
theorem format_pure_digit_lift (P : FormatPureSources G) {K : Set ℝ} {p M : ℕ} {ρ C : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hM : ((M:ℝ)/(1-ρ))*ρ ≤ 1/2)
    (tag : ℝ → Stream p) (hm : ∀ j, Measurable (fun x => tag x j)) (hC : 0 ≤ C)
    (ht : ∀ x ∈ K, ∀ y ∈ K, ∀ j, SamePrefix (tag x) (tag y) j → dist x y ≤ C*ρ^j)
    (f : Discrete G d b p M) (hf : ZeroError G f) :
    ∃ g : Analog G d b, Exact G K g ∧
      (∀ v, P.source v → Measurable (g v) ∧ ∀ z, ‖g v z‖ ≤ (M:ℝ)/(1-ρ)) ∧
      (∀ v, ¬ P.source v → LipschitzWith (Real.toNNReal (2*max C ((M:ℝ)/(1-ρ)))) (g v)) := by
  classical
  let D : SourceDigits ∅ p ρ := ⟨tag,1,0,zero_lt_one,le_rfl,
    fun _ hx => False.elim hx, fun _ hx => False.elim hx⟩
  let Y := digitRun G D f
  let U := max C ((M:ℝ)/(1-ρ))
  let L := Real.toNNReal (2*U)
  have hU : 0 ≤ U := hC.trans (le_max_left _ _)
  let A (x : Source d) (j : ℕ) : ∀ i, Digits p (d i) := fun i k => tag (x i k) j
  let W (x : Source d) (j : ℕ) := run G f (A x j)
  let grd (v : Fin n) (z : Inputs G (fun i => Block (d i))
      (fun w => Block (outputDim G d b w)) v) (h : P.source v) : Block (outputDim G d b v) :=
    fun k => digitValue (p := M) ρ fun j =>
      Fin.cast (by simp [outputBase, P.wire v h]) ((f v
        (fun i l => tag (z.1 i l) j, fun w => (Finset.notMem_empty w.val (P.root v h ▸ w.property)).elim)) k)
  have hgrd (v : Fin n) (h : P.source v) : Measurable (fun z => grd v z h) ∧
      ∀ z, ‖grd v z h‖ ≤ (M:ℝ)/(1-ρ) := by
    constructor
    · apply Measurable.of_eval
      intro k
      unfold grd digitValue
      apply Measurable.tsum
      intro j
      apply Measurable.mul_const
      apply (measurable_of_countable (fun (u : Digits (outputBase G p M v) (outputDim G d b v)) =>
        ((Fin.cast (by simp [outputBase, P.wire v h]) (u k) : Fin M) : ℝ))).comp
      apply (measurable_of_countable (f v)).comp
      apply Measurable.prodMk
      · apply Measurable.of_eval
        intro i
        apply Measurable.of_eval
        intro l
        exact (hm j).comp ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst))
      · exact measurable_const
    · intro z
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro k
      let a (j : ℕ) : Fin M := Fin.cast (by simp [outputBase, P.wire v h]) ((f v
        (fun i l => tag (z.1 i l) j, fun w => (Finset.notMem_empty w.val (P.root v h ▸ w.property)).elim)) k)
      change ‖digitValue ρ a‖ ≤ _
      have hs := digit_summable hρ.le hρ₁ a
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun j => by positivity)]
      calc
        _ ≤ ∑' j : ℕ, (M:ℝ)*ρ^j := hs.tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_right (by exact_mod_cast (a j).isLt.le) (pow_nonneg hρ.le _))
          ((summable_geometric_of_lt_one hρ.le hρ₁).mul_left _)
        _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ₁, div_eq_mul_inv]
  have hroot (v : Fin n) (h : P.source v) (x : Source d) :
      grd v (ports G v x (Y x)) h = Y x v := by
    dsimp only [Y, digitRun, grd]
    rw [dite_eq_left (P.wire v h)]
    funext k
    apply congrArg (digitValue (p := M) ρ)
    funext j
    congr 2
    rw [run_ports]
    apply congrArg (fun z => f v z k)
    apply Prod.ext
    · rfl
    · funext w
      exact (Finset.notMem_empty w.val (P.root v h ▸ w.property)).elim
  have hlocal (v : Fin n) (hv : ¬ P.source v) (x y : Source d) (hx : Supported K x)
      (hy : Supported K y) :
      dist (Y x v) (Y y v) ≤ (L:ℝ) * dist (ports G v x (Y x)) (ports G v y (Y y)) := by
    let Q (z : Source d) (j : ℕ) := ports G v (A z j) (W z j)
    let Δ := dist (ports G v x (Y x)) (ports G v y (Y y))
    have hout (j : ℕ) (hh : ∀ l < j, Q x l = Q y l) : dist (Y x v) (Y y v) ≤ U*ρ^j := by
      have he (l : ℕ) (hl : l < j) : W x l v = W y l v := by
        change run G f (A x l) v = run G f (A y l) v
        rw [run_ports, run_ports]
        exact congrArg (f v) (hh l hl)
      apply (dist_pi_le_iff (mul_nonneg hU (pow_nonneg hρ.le _))).mpr
      intro k
      by_cases h : G.demand v = none
      · have hpref : SamePrefix
            (fun l => Fin.cast (by simp [outputBase, h]) (W x l v k) : Stream M)
            (fun l => Fin.cast (by simp [outputBase, h]) (W y l v k)) j :=
          fun l hl => congrArg (fun z => Fin.cast (by simp [outputBase, h]) (z k)) (he l hl)
        simp only [Y, digitRun, dite_eq_left h]
        exact (digit_prefix_upper hρ.le hρ₁ hpref).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
      · obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
        rw [show Y x v = wanted G hi x from digitRun_terminal G D f x hi,
          show Y y v = wanted G hi y from digitRun_terminal G D f y hi]
        let k' := Fin.cast (m := d i) (by simp [outputDim, hi]) k
        have hk : SamePrefix (tag (x i k')) (tag (y i k')) j := by
          intro l hl
          have hw := he l hl
          change run G f (A x l) v = run G f (A y l) v at hw
          rw [hf _ v i hi, hf _ v i hi] at hw
          exact Fin.cast_injective _ (congrFun hw k)
        exact (ht _ (hx i k') _ (hy i k') j hk).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.le _))
    have hin (j : ℕ) (hh : Δ < ρ^j/2) : Q x j = Q y j := by
      apply Prod.ext
      · funext i
        exact (Finset.notMem_empty i.val (P.noRaw v hv ▸ i.property)).elim
      · funext w k
        by_contra hn
        have hw := G.incomingWire v w w.property
        have hs : dist (Y x w k) (Y y w k) ≤ Δ := calc
          _ ≤ dist (Y x w) (Y y w) := dist_le_pi_dist _ _ _
          _ ≤ dist (ports G v x (Y x)).2 (ports G v y (Y y)).2 := dist_le_pi_dist _ _ _
          _ ≤ _ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _
        have hb := digit_disagreement_lower hρ hρ₁ hM
          (x := fun l => Fin.cast (by simp [outputBase, hw]) (W x l w k))
          (y := fun l => Fin.cast (by simp [outputBase, hw]) (W y l w k)) (j := j)
          (fun h => hn (Fin.cast_injective _ h))
        dsimp only [Y, digitRun] at hs
        rw [dite_eq_left hw, dite_eq_left hw] at hs
        linarith
    rw [show (L:ℝ) = 2*U from Real.coe_toNNReal _ (by positivity)]
    by_cases h : ∃ j, Q x j ≠ Q y j
    · let j := Nat.find h
      have h' : ρ^j/2 ≤ Δ := le_of_not_gt fun hh => Nat.find_spec h (hin j hh)
      calc
        _ ≤ U*ρ^j := hout j fun l hl => not_not.mp (Nat.find_min h hl)
        _ = 2*U*(ρ^j/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
    · have ht₀ : Tendsto (fun j : ℕ => U*ρ^j) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).const_mul U
      have h₀ : dist (Y x v) (Y y v) ≤ 0 := by
        apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht₀
        exact fun j => hout j fun l _ => not_not.mp fun hh => h ⟨l,hh⟩
      exact h₀.trans (by positivity)
  let X := {x : Source d // Supported K x}
  let port (v : Fin n) (x : X) := ports G v x.val (Y x.val)
  let localMap (v : Fin n) (z : Inputs G (fun i => Block (d i))
      (fun w => Block (outputDim G d b w)) v) :=
    if h : z ∈ range (port v) then Y (Classical.choose h).val v else 0
  have hlocalMap (v : Fin n) (hv : ¬ P.source v) (x : X) : localMap v (port v x) = Y x.val v := by
    let h : port v x ∈ range (port v) := mem_range_self x
    have he : port v (Classical.choose h) = port v x := Classical.choose_spec h
    unfold localMap
    rw [dite_eq_left h]
    apply dist_le_zero.mp
    simpa [port, he] using hlocal v hv (Classical.choose h).val x.val (Classical.choose h).property x.property
  have hExt (v : Fin n) (hv : ¬ P.source v) : ∃ g, LipschitzWith L g ∧ EqOn (localMap v) g (range (port v)) := by
    have h : LipschitzOnWith L (localMap v) (range (port v)) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [hlocalMap v hv, hlocalMap v hv]
      exact hlocal v hv _ _ x.property y.property
    exact h.extend_pi
  choose ext he heq using hExt
  let g : Analog G d b := fun v z => if h : P.source v then grd v z h else ext v h z
  have hr (x : X) (v : Fin n) : run G g x.val v = Y x.val v := by
    apply run_unique
    intro w
    by_cases hw : P.source w
    · exact (hroot w hw x.val).symm.trans (by simp [g, hw])
    · exact (hlocalMap w hw x).symm.trans (((heq w hw) (mem_range_self x)).trans (by simp [g, hw, port]))
  refine ⟨g,fun x hx v i hi => (hr ⟨x,hx⟩ v).trans (digitRun_terminal G D f x hi),?_,?_⟩
  · intro v hv
    simpa [g,hv] using hgrd v hv
  · intro v hv
    simpa [g,hv] using he v hv

#print axioms Network.format_pure_digit_lift

/-- Exact interval lifting on the same DAG and widths whenever the source
    radix is large enough to leave separation on the wire alphabet. -/
theorem format_pure_interval_digits (P : FormatPureSources G) {p M : ℕ} (hp : 1 < p)
    (hsep : 2*M+1 ≤ p) (f : Discrete G d b p M) (hf : ZeroError G f) :
    let ρ := (p:ℝ)⁻¹
    ∃ g : Analog G d b, Exact G (Icc 0 1) g ∧
      (∀ v, P.source v → Measurable (g v) ∧ ∀ z, ‖g v z‖ ≤ (M:ℝ)/(1-ρ)) ∧
      (∀ v, ¬ P.source v → LipschitzWith (Real.toNNReal (2*max 1 ((M:ℝ)/(1-ρ)))) (g v)) := by
  let : NeZero p := ⟨(zero_lt_one.trans hp).ne'⟩
  let ρ := (p:ℝ)⁻¹
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hp')
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ hp'
  have hMp : 2*(M:ℝ)+1 ≤ p := by exact_mod_cast hsep
  have hsep' : ((M:ℝ)/(1-ρ))*ρ ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [show ((M:ℝ)/(1-ρ))*ρ*2 = (2*M)/(p-1) by
      dsimp [ρ]; field_simp]
    exact (div_le_one (by linarith)).mpr (by linarith)
  let tag (x : ℝ) (j : ℕ) := intervalDigit p j x
  have hm (j : ℕ) : Measurable (fun x => tag x j) :=
    (measurable_of_countable (fun k : ℕ => (⟨k % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p))).comp
      (measurable_prefixIndex p (j+1))
  apply format_pure_digit_lift P hρ hρ₁ hsep' tag hm zero_le_one _ f hf
  intro x hx y hy j hj
  have hprefix : prefixIndex p j x = prefixIndex p j y := by
    induction j with
    | zero => simp only [prefixIndex_zero]
    | succ j ih =>
      exact prefix_of_digit hx hy (ih fun l hl => hj l (Nat.lt_succ_of_lt hl)) (hj j (Nat.lt_succ_self _))
  simpa only [one_mul] using prefix_dist (NeZero.pos p) hx hy hprefix

#print axioms Network.format_pure_interval_digits

end Network
