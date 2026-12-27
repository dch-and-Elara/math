import Network.FormatRMSConverse

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s : ℕ} {S : SideInfo s}

noncomputable def formatBinaryInf (S : SideInfo s) : ℝ := sInf (IndexBinaryRates S)

theorem formatBinaryRates_nonempty (S : SideInfo s) : (IndexBinaryRates S).Nonempty := by
  let f : IndexBinary S 1 s := ⟨fun x i => x i 0, fun i z _ => z.1 i⟩
  refine ⟨(s:ℝ)/1, 1, s, by decide, f, ?_, rfl⟩
  intro x _ i
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]

theorem formatBinaryRates_bddBelow (S : SideInfo s) : BddBelow (IndexBinaryRates S) := by
  refine ⟨0, ?_⟩
  rintro r ⟨d,b,_,_,_,rfl⟩
  positivity

theorem formatBinaryInf_nonneg (S : SideInfo s) : 0 ≤ formatBinaryInf S :=
  le_csInf (formatBinaryRates_nonempty S) (fun _ ⟨_,_,_,_,_,hr⟩ => hr ▸ by positivity)

theorem formatBinaryInf_le {d b : ℕ} (g : IndexBinary S d b) (hd : 0 < d)
    (hg : IndexExact univ g) : formatBinaryInf S * d ≤ b := by
  have hv : formatBinaryInf S ≤ (b:ℝ)/d :=
    csInf_le (formatBinaryRates_bddBelow S) ⟨d,b,hd,g,hg,rfl⟩
  exact (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mp hv

/-- Closed rate formula for the actual bounded encoder and uniform decoder
    gain model, in the dyadic-prefix convention. -/
theorem format_dyadic_RMS_rate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (hs : 0 < s) :
    FormatIndexRMSRegion S μ = Ici (formatPrefixUpperDimension μ 2 * formatBinaryInf S) := by
  apply le_antisymm (format_dyadic_converse hμ hs (formatBinaryInf_nonneg S) formatBinaryInf_le)
  intro ρ hρ
  let α := formatPrefixUpperDimension μ 2
  have hα := (formatPrefixUpper_bounds μ hμ).1
  have hstrict {r : ℝ} (hr : α * formatBinaryInf S < r) : r ∈ FormatIndexRMSLimits S μ := by
    by_cases hz : α = 0
    · obtain ⟨_, ⟨d,b,hd,g,hg,rfl⟩⟩ := formatBinaryRates_nonempty S
      apply format_dyadic_achievable μ hμ hd g hg
      change α * (b / (d:ℝ)) < r
      simpa only [hz, zero_mul] using hr
    · have hp : 0 < α := hα.lt_of_ne (Ne.symm hz)
      have hi : formatBinaryInf S < r/α := (lt_div_iff₀ hp).mpr (by simpa only [mul_comm] using hr)
      obtain ⟨_, ⟨d,b,hd,g,hg,rfl⟩, hv⟩ := exists_lt_of_csInf_lt (formatBinaryRates_nonempty S) hi
      exact format_dyadic_achievable μ hμ hd g hg (by
        have h := (lt_div_iff₀ hp).mp hv
        simpa only [mul_comm] using h)
  have hT : Tendsto (fun n : ℕ => ρ + 1/((n : ℝ)+1)) atTop (𝓝 ρ) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ρ
  apply mem_closure_of_tendsto hT
  exact Eventually.of_forall fun n => hstrict (hρ.trans_lt (lt_add_of_pos_right _ (by positivity)))

#print axioms Network.format_dyadic_RMS_rate

end Network
