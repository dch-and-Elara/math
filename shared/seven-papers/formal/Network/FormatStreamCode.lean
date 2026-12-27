import Network.FormatTruncation

namespace Network

open Set Filter MeasureTheory Finset
open scoped _root_.Topology ENNReal NNReal

variable {s d b ℓ c : ℕ} {S : SideInfo s}

private noncomputable def formatPacketFields (u v s : ℕ) :
    (Digits 2 u × (Fin s → Digits 2 v)) ≃ Digits 2 (u+v*s) :=
  Fintype.equivOfCardEq (by simp [Digits, pow_mul, pow_add])

/-- A finite horizon of variable-length complete binary subblocks and raw
    prefix parity bits, sent through the actual separated stream. A fixed
    slot delay supplies one receiver gain for every horizon. -/
theorem format_index_prefix_stream {B : ℕ} [NeZero B] (hB : 1 < B)
    {h : ℕ} (hh : 0 < h) (hb : 0 < b)
    (hsep : ((2^h : ℕ) : ℝ)/(1-((B : ℝ)⁻¹))*((B : ℝ)⁻¹) ≤ 1/2)
    (base : IndexBinary S ℓ c) (hbase : IndexExact Set.univ base)
    (blocks : ℕ → ℕ) (J D : ℕ)
    (hslot : ∀ j ≤ J, formatPacketOffset (fun k => blocks k*c+d*s) j ≤ (j+D)*(b*h))
    (E : (j : Fin J) → (Fin d → Fin (B^(j.val+1))) → Digits 2 (blocks j*ℓ))
    (Good : Set (Fin s → Block d))
    (hraw : ∀ x ∈ Good, ∀ i k, x i k ∈ Set.Icc 0 1)
    (hgood : ∀ (j : Fin J) (i : Fin s) x y, x ∈ Good → y ∈ Good →
      wordLabel (formatPrefix B j) (x i) = wordLabel (formatPrefix B j) (y i) →
      E j (wordLabel (formatPrefix B (j.val+1)) (x i)) =
        E j (wordLabel (formatPrefix B (j.val+1)) (y i)) →
      wordLabel (formatPrefix B (j.val+1)) (x i) = wordLabel (formatPrefix B (j.val+1)) (y i)) :
    ∃ f : IndexCode S d b ℝ ℝ, Measurable f.send ∧
      EncoderBound f (((2^h : ℕ) : ℝ)/(1-((B : ℝ)⁻¹))) ∧
      DecoderGains f ⟨2*(B : ℝ)^(D+1), by positivity⟩ ∧
      (∀ x ∈ Good, ∀ i k, f.decode i (f.send x, fun j => x j) k =
        formatPrefixRepresentative B J (x i k)) ∧
      ∀ i z k, f.decode i z k ∈ Set.Icc 0 1 := by
  classical
  let X := Fin s → Block d
  let ρ := (B : ℝ)⁻¹
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hB')
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ hB'
  choose g hg using fun (j : Fin J) => index_parallel base hbase (blocks j)
  let src (j : Fin J) (x : X) (i : Fin s) := E j (wordLabel (formatPrefix B (j.val+1)) (x i))
  let parity (j : Fin J) (x : X) (i : Fin s) (k : Fin d) :=
    prefixParity (prefixIndex B (j.val+1) (x i k))
  let len (j : ℕ) := blocks j*c+d*s
  let pkt (x : X) (j : Fin J) : Digits 2 (len j) :=
    formatPacketFields (blocks j*c) d s ((g j).send (src j x), parity j x)
  let bits (x : X) := formatPacketBits len J (pkt x)
  let send (x : X) := formatPackSend ρ h b (bits x)
  have hm : Measurable send := by
    apply formatPackSend_measurable hρ.le hρ₁
    intro n
    apply formatPacketBits_measurable
    intro j k
    have hs : Measurable (src j) := Measurable.of_eval fun i => (measurable_of_finite (E j)).comp
      ((measurable_wordLabel (formatPrefix_measurable B (j.val+1))).comp (measurable_pi_apply i))
    have hp : Measurable (parity j) := Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_of_countable prefixParity).comp ((measurable_prefixIndex B (j.val+1)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply i)))
    exact (measurable_of_finite (fun z => formatPacketFields (blocks j*c) d s z k)).comp
      (((measurable_of_finite (g j).send).comp hs).prodMk hp)
  let Y (x : X) (i : Fin s) (k : Fin d) := formatPrefixRepresentative B J (x i k)
  let L : NNReal := ⟨2*(B : ℝ)^(D+1), by positivity⟩
  have hY (x : X) (_ : x ∈ Good) (i : Fin s) (k : Fin d) : Y x i k ∈ Set.Icc 0 1 := by
    have hr := formatPrefixRepresentative_mem (j := J) (NeZero.pos B) (x i k)
    exact ⟨hr.1, hr.2.le⟩
  have hLip (i : Fin s) (x y : X) (hx : x ∈ Good) (hy : y ∈ Good) :
      dist (Y x i) (Y y i) ≤ (L : ℝ) *
        dist (send x, fun w : S i => x w) (send y, fun w : S i => y w) := by
    let Δ := dist (send x, fun w : S i => x w) (send y, fun w : S i => y w)
    have hdw : dist (send x) (send y) ≤ Δ := by
      dsimp [Δ]
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hp (j : ℕ) (hj : j ≤ J) (hΔ : Δ < (1/2 : ℝ)*ρ^(j+D)) :
        wordLabel (formatPrefix B j) (x i) = wordLabel (formatPrefix B j) (y i) := by
      induction j with
      | zero =>
        funext k
        apply Fin.ext
        simp
      | succ j ih =>
        let j' : Fin J := ⟨j, by omega⟩
        have hΔ' : Δ < (1/2 : ℝ)*ρ^(j+D) := hΔ.trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ₁.le (by omega)) (by norm_num))
        have hpre := ih (by omega) hΔ'
        have hbits := formatPackSend_recover hρ hρ₁ hh hb hsep (bits x) (bits y)
          (J := j+1+D) (hdw.trans_lt hΔ)
        have hpkt : pkt x j' = pkt y j' := by
          funext k
          have hidx : formatPacketOffset len j + k.val < (j+1+D)*(b*h) := by
            apply lt_of_lt_of_le _ (hslot (j+1) hj)
            rw [formatPacketOffset_succ]
            exact Nat.add_lt_add_left k.isLt _
          have he := hbits _ hidx
          exact (formatPacketBits_read len J (pkt x) j' k).symm.trans
            (he.trans (formatPacketBits_read len J (pkt y) j' k))
        have he := (formatPacketFields (blocks j'*c) d s).injective hpkt
        have hf : (g j').send (src j' x) = (g j').send (src j' y) := congrArg Prod.fst he
        have hpar : parity j' x = parity j' y := congrArg Prod.snd he
        have hside (w : S i) : src j' x w = src j' y w := by
          have hsideDist (k : Fin d) : dist (x w k) (y w k) ≤ Δ := calc
            _ ≤ dist (x w) (y w) := dist_le_pi_dist _ _ _
            _ ≤ dist (fun w : S i => x w) (fun w : S i => y w) := dist_le_pi_dist _ _ _
            _ ≤ Δ := by dsimp [Δ]; rw [Prod.dist_eq]; exact le_max_right _ _
          have ht : Δ < ρ^(j+1) := hΔ.trans_le
            ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ₁.le (by omega))
              (by norm_num : (0 : ℝ) ≤ 1/2)).trans
              (mul_le_of_le_one_left (pow_nonneg hρ.le _) (by norm_num)))
          have hw : wordLabel (formatPrefix B (j+1)) (x w) =
              wordLabel (formatPrefix B (j+1)) (y w) := by
            funext k
            exact Fin.ext (prefix_parity_stable (NeZero.pos B) (hraw x hx w k)
              (hraw y hy w k) ((hsideDist k).trans_lt ht) (congrFun (congrFun hpar w.val) k))
          exact congrArg (E j') hw
        have hsrc : src j' x i = src j' y i := by
          rw [← hg j' (src j' x) (fun _ _ => trivial) i, ← hg j' (src j' y) (fun _ _ => trivial) i]
          exact congrArg ((g j').decode i) (Prod.ext hf (funext hside))
        exact hgood j' i x y hx hy hpre hsrc
    change dist (Y x i) (Y y i) ≤ (L : ℝ)*Δ
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).2
    intro k
    let a (j : ℕ) := prefixIndex B (j+1) (Y x i k)
    let z (j : ℕ) := prefixIndex B (j+1) (Y y i k)
    have hcoef : 1/((1/2 : ℝ)*ρ^(D+1)) = (L : ℝ) := by
      dsimp [L, ρ]
      rw [inv_pow]
      field_simp <;> rfl
    rw [← hcoef]
    apply prefix_lipschitz hρ hρ₁ (by positivity : 0 < (1/2 : ℝ)*ρ^(D+1))
      zero_le_one dist_nonneg a z
    · intro j hpre
      have he : prefixIndex B j (Y x i k) = prefixIndex B j (Y y i k) := by
        cases j with
        | zero => simp [prefixIndex_zero]
        | succ j => exact hpre j (by omega)
      simpa [ρ] using prefix_dist (NeZero.pos B) (hY x hx i k) (hY y hy i k) he
    · intro j hj
      have hobs : Δ < (1/2 : ℝ)*ρ^(j+1+D) := by
        rwa [show j+1+D = D+1+j by omega, pow_add, ← mul_assoc]
      by_cases hJ : j+1 ≤ J
      · have he := congrArg Fin.val (congrFun (hp (j+1) hJ hobs) k)
        change prefixIndex B (j+1) (x i k) = prefixIndex B (j+1) (y i k) at he
        exact (formatPrefixRepresentative_earlier (NeZero.pos B) (hraw x hx i k) hJ).trans
          (he.trans (formatPrefixRepresentative_earlier (NeZero.pos B) (hraw y hy i k) hJ).symm)
      · have hΔ : Δ < (1/2 : ℝ)*ρ^(J+D) := hobs.trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ₁.le (by omega)) (by norm_num))
        have he := congrArg Fin.val (congrFun (hp J le_rfl hΔ) k)
        have hY' : Y x i k = Y y i k := by
          change prefixIndex B J (x i k) = prefixIndex B J (y i k) at he
          simp [Y, formatPrefixRepresentative, he]
        simp [a, z, hY']
  obtain ⟨f, hf, hgain, hy, hi⟩ := format_index_extend_on (S := S) send L Good Y hY hLip
  refine ⟨f, hf ▸ hm, ?_, hgain, ?_, hi⟩
  · rw [EncoderBound, hf]
    exact fun x _ k => formatPackSend_bound hρ.le hρ₁ h b (bits x) k
  · intro x hx i k
    rw [hf]
    exact congrFun (hy x hx i) k

#print axioms Network.format_index_prefix_stream

end Network
