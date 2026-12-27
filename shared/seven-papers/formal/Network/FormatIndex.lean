import Network.DecoderOnly
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Log

namespace Network

open Set Filter Finset
open scoped _root_.Topology

/-- Finite translation covering for a group of binary-sized order. -/
theorem format_cover_translate {X : Type*} [AddGroup X] [Fintype X]
    {r : ℕ} (hX : Fintype.card X = 2^r) (Bad : Finset X)
    (hB : 2 * Bad.card ≤ Fintype.card X) :
    ∃ T : Fin (r+1) → X, ∀ x, ∃ k, x + T k ∉ Bad := by
  classical
  let Fail (x : X) : Finset (Fin (r+1) → X) :=
    univ.filter fun v => ∀ k, x + v k ∈ Bad
  have hcard (x : X) : (Fail x).card = Bad.card^(r+1) := by
    let e : ↥(Fail x) ≃ (Fin (r+1) → ↥Bad) :=
      { toFun := fun v k => ⟨x + v.val k, (mem_filter.mp v.property).2 k⟩
        invFun := fun v => ⟨fun k => -x + (v k).val,
          mem_filter.mpr ⟨mem_univ _, fun k => by simp⟩⟩
        left_inv := fun v => by ext k; simp
        right_inv := fun v => by funext k; exact Subtype.ext (by simp) }
    simpa using Fintype.card_congr e
  let FailAll := (univ : Finset X).biUnion Fail
  have hFail : FailAll.card ≤ Fintype.card X * Bad.card^(r+1) := by
    simpa [FailAll, hcard] using (card_biUnion_le (s := (univ : Finset X)) (t := Fail))
  have hsmall : Fintype.card X * Bad.card^(r+1) < Fintype.card X ^ (r+1) := by
    by_cases hz : Bad.card = 0
    · simp [hz, hX]
    · calc
        _ < 2^(r+1) * Bad.card^(r+1) :=
          Nat.mul_lt_mul_of_pos_right (by rw [hX, pow_succ]; omega)
            (pow_pos (Nat.pos_of_ne_zero hz) _)
        _ = (2 * Bad.card)^(r+1) := (mul_pow ..).symm
        _ ≤ _ := Nat.pow_le_pow_left hB _
  have hlt : FailAll.card < (univ : Finset (Fin (r+1) → X)).card := by
    simpa using hFail.trans_lt hsmall
  obtain ⟨T, _, hT⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨T, fun x => ?_⟩
  by_contra! hbad
  exact hT (mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩)

variable {s d b : ℕ} {S : SideInfo s}

def FormatIndexSuccess (f : IndexBinary S d b) (x : Fin s → Digits 2 d) : Prop :=
  ∀ i, f.decode i (f.send x, fun j => x j) = x i

noncomputable def formatIndexSuccessProbability (f : IndexBinary S d b) : ℝ :=
  open Classical in
  ((univ.filter (FormatIndexSuccess f)).card : ℝ) / Fintype.card (Fin s → Digits 2 d)

/-- The header selects a successful translation. Receivers translate only
    their authorized side messages and undo the shift on their own demand. -/
theorem format_index_error_remove (f : IndexBinary S d b)
    (hf : 1/2 ≤ formatIndexSuccessProbability f) :
    ∃ g : IndexBinary S d (Nat.clog 2 (d*s+1) + b), IndexExact univ g := by
  classical
  let X := Fin s → Digits 2 d
  let Bad : Finset X := univ.filter fun x => ¬ FormatIndexSuccess f x
  let h := Nat.clog 2 (d*s+1)
  have hc : Fintype.card X = 2^(d*s) := by simp [X, ← pow_mul]
  have hN : 0 < (Fintype.card X : ℝ) := by rw [hc]; positivity
  have hp : (Fintype.card X : ℝ) ≤ 2 * (univ.filter (FormatIndexSuccess f)).card := by
    unfold formatIndexSuccessProbability at hf
    have := (le_div_iff₀ hN).mp hf
    linarith
  have hpart : (univ.filter (FormatIndexSuccess f)).card + Bad.card = Fintype.card X := by
    simpa [Bad] using (Finset.card_filter_add_card_filter_not
      (s := (univ : Finset X)) (FormatIndexSuccess f))
  have hpNat : Fintype.card X ≤ 2 * (univ.filter (FormatIndexSuccess f)).card := by exact_mod_cast hp
  have hb : 2 * Bad.card ≤ Fintype.card X := by omega
  obtain ⟨T, hT⟩ := format_cover_translate hc Bad hb
  let sel (x : X) := (hT x).choose
  have hj (x : X) : FormatIndexSuccess f (x + T (sel x)) := by
    have hh := (hT x).choose_spec
    simpa [Bad, sel] using hh
  obtain ⟨E⟩ : Nonempty (Fin (d*s+1) ↪ Digits 2 h) :=
    Function.Embedding.nonempty_of_card_le (by simpa [h] using Nat.le_pow_clog (by decide : 1 < 2) (d*s+1))
  let decodeHeader := Function.invFun E
  let g : IndexBinary S d (h + b) :=
    ⟨fun x => Fin.addCases (E (sel x)) (f.send (x + T (sel x))),
      fun i z =>
        let k := decodeHeader (fun j => z.1 (Fin.castAdd b j))
        f.decode i (fun j => z.1 (Fin.natAdd h j), fun j => z.2 j + T k j) - T k i⟩
  refine ⟨g, fun x _ i => ?_⟩
  have ht (j : Fin h) : g.send x (Fin.castAdd b j) = E (sel x) j := by simp [g]
  have hu (j : Fin b) : g.send x (Fin.natAdd h j) = f.send (x + T (sel x)) j := by simp [g]
  change f.decode i
    ((fun j => g.send x (Fin.natAdd h j)), fun j =>
      x j + T (decodeHeader (fun j => g.send x (Fin.castAdd b j))) j) -
      T (decodeHeader (fun j => g.send x (Fin.castAdd b j))) i = x i
  simp only [ht, hu]
  have he : decodeHeader (fun j => E (sel x) j) = sel x := Function.leftInverse_invFun E.injective (sel x)
  rw [he]
  exact (congrArg (fun z => z - T (sel x) i) (hj x i)).trans (add_sub_cancel_right _ _)

/-- The logarithmic header has vanishing normalized cost. -/
theorem format_header_negligible (s : ℕ) :
    Tendsto (fun d : ℕ => (Nat.clog 2 (d*s+1) : ℝ)/d) atTop (𝓝 0) := by
  have hlog (n : ℕ) (hn : 0 < n) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he | ht
    · subst n
      simp
    · have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) ht
      have hr : (2 : ℝ)^(Nat.clog 2 n).pred < n := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 ht
      have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hr
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      have he : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n).pred : ℝ) + 1 := by
        exact_mod_cast (Nat.succ_pred_eq_of_pos hc).symm
      linarith
  have hupper : ∀ᶠ d : ℕ in atTop, (Nat.clog 2 (d*s+1) : ℝ)/d ≤
      (Real.logb 2 (s+1) + 1)/d + Real.logb 2 d/d := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hh : ((d*s+1 : ℕ) : ℝ) ≤ ((s : ℝ)+1)*d := by
      push_cast
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show 0 < ((d*s+1 : ℕ) : ℝ) from by positivity) hh
    rw [Real.logb_mul (by positivity : (s : ℝ)+1 ≠ 0) hd'.ne'] at hl
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((hlog _ (by omega)).trans (by linarith)) hd'.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ _ hupper
  · have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 (s+1) + 1)).add
      ((Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h
  · exact Eventually.of_forall fun _ => by positivity

/-- Binary index-coding rates for sequences with vanishing simultaneous
    block error. -/
def FormatIndexVanishing (S : SideInfo s) : Set ℝ :=
  {r | ∃ (d b : ℕ → ℕ) (f : ∀ k, IndexBinary S (d k) (b k)),
    (∀ k, 0 < d k) ∧ Tendsto d atTop atTop ∧
    Tendsto (fun k => formatIndexSuccessProbability (f k)) atTop (𝓝 1) ∧
    Tendsto (fun k => (b k : ℝ)/d k) atTop (𝓝 r)}

/-- The binary zero-error and vanishing-error closed rates coincide for
    ordinary central index coding. -/
theorem format_index_vanishing_eq_binary (S : SideInfo s) :
    closure (FormatIndexVanishing S) = IndexBinaryRegion S := by
  classical
  apply le_antisymm
  · apply closure_minimal _ (isClosed_closure)
    intro r hr
    obtain ⟨d, b, f, hd, hD, hprob, hrate⟩ := hr
    have hhalf : ∀ᶠ k in atTop, 1/2 ≤ formatIndexSuccessProbability (f k) :=
      (hprob.eventually (Ioi_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))).mono
        fun _ h => le_of_lt h
    have hnew : Tendsto (fun k => ((Nat.clog 2 (d k*s+1) + b k : ℕ) : ℝ) / d k) atTop (𝓝 r) := by
      have h := ((format_header_negligible s).comp hD).add hrate
      simpa [Function.comp_def, Nat.cast_add, add_div] using h
    apply mem_closure_of_tendsto hnew
    exact hhalf.mono fun k hk => by
      obtain ⟨g, hg⟩ := format_index_error_remove (f k) hk
      exact ⟨d k, _, hd k, g, hg, rfl⟩
  · apply closure_mono
    intro r hr
    obtain ⟨d, b, hd, f, hf, rfl⟩ := hr
    have hrep (k : ℕ) : ∃ g : IndexBinary S ((k+1)*d) ((k+1)*b), IndexExact univ g :=
      index_parallel f hf (k+1)
    choose g hg using hrep
    refine ⟨fun k => (k+1)*d, fun k => (k+1)*b, g,
      fun k => Nat.mul_pos (by omega) hd, ?_, ?_, ?_⟩
    · apply tendsto_atTop_mono (fun k => ?_) tendsto_id
      exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_right ((k+1)) hd)
    · have hprob (k : ℕ) : formatIndexSuccessProbability (g k) = 1 := by
        have he : Finset.univ.filter (FormatIndexSuccess (g k)) = Finset.univ :=
          Finset.filter_true_of_mem fun x _ i => hg k x (fun _ _ => trivial) i
        rw [formatIndexSuccessProbability, he, Finset.card_univ, div_self]
        exact_mod_cast Fintype.card_ne_zero
      simp [hprob]
    · apply tendsto_const_nhds.congr
      intro k
      push_cast
      exact (mul_div_mul_left _ _ (by positivity : (k : ℝ) + 1 ≠ 0)).symm

#print axioms Network.format_index_vanishing_eq_binary

#print axioms Network.format_cover_translate
#print axioms Network.format_index_error_remove

end Network
