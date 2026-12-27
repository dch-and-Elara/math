import Network.FormatStream

namespace Network

open Set Filter MeasureTheory Finset
open scoped _root_.Topology ENNReal NNReal

private noncomputable def formatBitDigit (h : ℕ) : Digits 2 h ≃ Fin (2^h) :=
  Fintype.equivFinOfCardEq (digits_card 2 h)

/-- Convert a serial bit stream to parallel separated-alphabet digits, with
    consecutive complete bits occupying consecutive positions. -/
noncomputable def formatPackDigit (h b : ℕ) (bits : ℕ → Fin 2) (k : Fin b) (j : ℕ) :
    Fin (2^h) :=
  formatBitDigit h (fun l => bits (j*(b*h) + k.val*h + l.val))

noncomputable def formatPackSend (ρ : ℝ) (h b : ℕ) (bits : ℕ → Fin 2) : Block b :=
  fun k => digitValue ρ (formatPackDigit h b bits k)

theorem formatPackSend_measurable {X : Type*} [MeasurableSpace X]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (h b : ℕ)
    (bits : X → ℕ → Fin 2) (hm : ∀ l, Measurable (fun x => bits x l)) :
    Measurable (fun x => formatPackSend ρ h b (bits x)) := by
  apply Measurable.of_eval
  intro k
  apply measurable_of_tendsto_metrizable (f := fun j x => ∑ l ∈ Finset.range j,
    (formatPackDigit h b (bits x) k l : ℝ)*ρ^l)
  · intro j
    apply Finset.measurable_sum
    intro l _
    apply Measurable.mul_const
    exact (measurable_of_finite (fun z : Digits 2 h => (formatBitDigit h z : ℝ))).comp
      (Measurable.of_eval fun a => hm (l*(b*h) + k.val*h + a.val))
  · apply tendsto_pi_nhds.mpr
    intro x
    exact (digit_summable hρ hρ₁ (formatPackDigit h b (bits x) k)).hasSum.tendsto_sum_nat

theorem formatPackSend_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h b : ℕ) (bits : ℕ → Fin 2) (k : Fin b) :
    |formatPackSend ρ h b bits k| ≤ ((2^h : ℕ) : ℝ)/(1-ρ) := by
  have he : digitValue ρ (fun _ => (0 : Fin (2^h))) = 0 := by simp [digitValue]
  have hh := digit_prefix_upper hρ hρ₁ (x := formatPackDigit h b bits k)
    (y := fun _ => (0 : Fin (2^h))) (j := 0) (fun _ hl => (Nat.not_lt_zero _ hl).elim)
  simpa [formatPackSend, he, Real.dist_eq] using hh

/-- Broadcast closeness reveals all bits in the requested complete slots.
    This bound is independent of how the bits themselves were generated. -/
theorem formatPackSend_recover {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {h b : ℕ} (hh : 0 < h) (hb : 0 < b)
    (hsep : (((2^h : ℕ) : ℝ)/(1-ρ))*ρ ≤ 1/2)
    (x y : ℕ → Fin 2) {J : ℕ}
    (hd : dist (formatPackSend ρ h b x) (formatPackSend ρ h b y) < (1/2 : ℝ)*ρ^J) :
    ∀ n < J*(b*h), x n = y n := by
  intro n hn
  let j := n/(b*h)
  let t := n%(b*h)
  have hcap : 0 < b*h := Nat.mul_pos hb hh
  have ht : t < b*h := Nat.mod_lt _ hcap
  have hJ : j < J := (Nat.div_lt_iff_lt_mul hcap).mpr hn
  let k : Fin b := ⟨t/h, (Nat.div_lt_iff_lt_mul hh).mpr ht⟩
  let l : Fin h := ⟨t%h, Nat.mod_lt _ hh⟩
  have hidx : j*(b*h) + k.val*h + l.val = n := by
    have he₁ := Nat.mod_add_div n (b*h)
    have he₂ := Nat.mod_add_div t h
    change j*(b*h) + (t/h)*h + t%h = n
    rw [Nat.mul_comm (t/h), add_assoc, add_comm (h*(t/h)), he₂,
      Nat.mul_comm j, add_comm]
    exact he₁
  have hst : formatPackDigit h b x k j = formatPackDigit h b y k j := by
    by_contra hn
    have hl := digit_disagreement_lower hρ hρ₁ hsep hn
    have hmono : ρ^J ≤ ρ^j :=
      pow_le_pow_of_le_one hρ.le hρ₁.le hJ.le
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans
      (hl.trans (dist_le_pi_dist _ _ k)))) hd
  have he := congrFun ((formatBitDigit h).injective hst) l
  simpa only [hidx] using he

/-- Sequential packet starting positions. -/
def formatPacketOffset (len : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, len i

theorem formatPacketOffset_mono (len : ℕ → ℕ) : Monotone (formatPacketOffset len) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hij) (fun _ _ _ => Nat.zero_le _)

theorem formatPacketOffset_succ (len : ℕ → ℕ) (j : ℕ) :
    formatPacketOffset len (j+1) = formatPacketOffset len j + len j :=
  Finset.sum_range_succ len j

private def formatPacketEmbedding (len : ℕ → ℕ) (J : ℕ) :
    ((j : Fin J) × Fin (len j)) ↪ ℕ where
  toFun p := formatPacketOffset len p.1 + p.2.val
  inj' := by
    intro p q he
    have hlt (a b : (j : Fin J) × Fin (len j)) (h : a.1 < b.1) :
        formatPacketOffset len a.1 + a.2.val < formatPacketOffset len b.1 + b.2.val := by
      calc
        _ < formatPacketOffset len a.1 + len a.1 := Nat.add_lt_add_left a.2.isLt _
        _ ≤ formatPacketOffset len b.1 := by
          rw [← formatPacketOffset_succ]
          exact formatPacketOffset_mono len (Nat.succ_le_of_lt h)
        _ ≤ _ := Nat.le_add_right _ _
    obtain ⟨i, u⟩ := p
    obtain ⟨j, v⟩ := q
    have hij : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim ((hlt ⟨i,u⟩ ⟨j,v⟩ h).ne he)
      · exact h
      · exact False.elim ((hlt ⟨j,v⟩ ⟨i,u⟩ h).ne he.symm)
    subst j
    apply congrArg (Sigma.mk i)
    apply Fin.ext
    exact Nat.add_left_cancel he

/-- Load the finite list of complete packets, filling unused positions by
    zero. This is the serial stream fed to the separated digit encoder. -/
noncomputable def formatPacketBits (len : ℕ → ℕ) (J : ℕ)
    (packet : (j : Fin J) → Digits 2 (len j)) (n : ℕ) : Fin 2 :=
  if h : n ∈ Set.range (formatPacketEmbedding len J) then
    packet h.choose.1 h.choose.2 else 0

theorem formatPacketBits_read (len : ℕ → ℕ) (J : ℕ)
    (packet : (j : Fin J) → Digits 2 (len j)) (j : Fin J) (k : Fin (len j)) :
    formatPacketBits len J packet (formatPacketOffset len j + k.val) = packet j k := by
  let p : (j : Fin J) × Fin (len j) := ⟨j,k⟩
  let e := formatPacketEmbedding len J
  change formatPacketBits len J packet (e p) = packet j k
  let he : e p ∈ Set.range e := mem_range_self p
  have hh : he.choose = p := e.injective he.choose_spec
  rw [formatPacketBits, dite_eq_left he, hh]

theorem formatPacketBits_measurable {X : Type*} [MeasurableSpace X]
    (len : ℕ → ℕ) (J : ℕ) (packet : X → (j : Fin J) → Digits 2 (len j))
    (hm : ∀ j k, Measurable (fun x => packet x j k)) (n : ℕ) :
    Measurable (fun x => formatPacketBits len J (packet x) n) := by
  unfold formatPacketBits
  split
  · exact hm _ _
  · exact measurable_const

#print axioms Network.formatPackSend_recover
#print axioms Network.formatPacketBits_read

end Network
