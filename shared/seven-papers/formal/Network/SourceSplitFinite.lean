import Network.SourceSplit

namespace Network.Source
open MeasureTheory
open scoped ENNReal

variable {s n t : ℕ} {S : SideInfo s} {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}
  {A K : Set ℝ} {L : ℝ → Fin 2} {R γ W δ : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

noncomputable def splitRisk (S : SideInfo s) (R δ : ℝ) (n : ℕ) :=
  (Fintype.card (DemandGate (indexDAG S)) : ℝ≥0∞) * ENNReal.ofReal ((2*R)^2) *
    ENNReal.ofReal ((s : ℝ) * (2 * (1 / (n * δ^2))))

noncomputable def splitWidth (s b n : ℕ) (p δ : ℝ) :=
  packedWidth s b ⌈n*(p+δ)⌉₊ ⌈n*δ⌉₊

theorem split_finite (H : Split K A L γ) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hR : 0 ≤ R) (hr : ∀ x ∈ K, |x| ≤ R)
    (hw : 2*R ≤ W) (hw' : 1 ≤ W) (ht : (2:ℝ)^t ≤ W)
    (hδ : 0 < δ) (htδ : 1 ≤ (t:ℝ)*δ) (hn : 0 < n)
    (hd : ∀ i, (n:ℝ) * (atomMass μ L 0 + δ) ≤ d i)
    {g : Analog (indexDAG S) d b} {C : Fin (s+1) → NNReal}
    (hg : Exact (indexDAG S) A g) (hl : Gains (indexDAG S) C g) (hc : ∀ v, (C v:ℝ) ≤ W) :
    ∃ F : Analog (indexDAG S) (fun _ => n) (fun _ => splitWidth s (b 0) n (atomMass μ L 1) δ),
      Gains (indexDAG S) (fun _ => ⟨W + W*W/γ,by have := H.pos; positivity⟩) F ∧
      normalizedMSE (indexDAG S) μ F ≤ splitRisk S R δ n := by
  let P (x : Fin s → Block n) := Supported K x ∧ x ∉ reject μ L δ s n
  have fit (x : Fin s → Block n) (hx : P x) (j : Fin s) (i : Fin 2) :
      ((slots (wordLabel L (x j)) i).card : ℝ) ≤ (n:ℝ) * (atomMass μ L i + δ) :=
    le_of_not_gt fun h => hx.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,h⟩⟩)
  have hm : n ≤ t * ⌈(n:ℝ)*δ⌉₊ := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil ((n:ℝ)*δ)) (Nat.cast_nonneg t)
    have he : (n:ℝ) ≤ t * ((n:ℝ)*δ) := by
      linarith [mul_le_mul_of_nonneg_left htδ (Nat.cast_nonneg n)]
    exact_mod_cast he.trans hh
  obtain ⟨F,hf⟩ := split_broadcast (r := ⌈n*(atomMass μ L 1+δ)⌉₊) H hR hr hw hw' ht
    (exact_index_bound hg hl hc) hm P (fun _ h => h.1)
    (fun x hx j => by exact_mod_cast (fit x hx j 0).trans (hd j))
    (fun x hx j => by exact_mod_cast (fit x hx j 1).trans (Nat.le_ceil _))
  let D : NNReal := ⟨W + W*W/γ,by have := H.pos; positivity⟩
  obtain ⟨G,hG,he⟩ := bounded_index_code (C := D) hK.measurableSet hμ hR hr
    (reject_measurable H.meas) hf
  have hh := ENNReal.ofReal_le_ofReal (reject_bound (μ := μ) (s := s) H.meas hn hδ)
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  exact ⟨G,hG,he.trans (mul_le_mul_right hh _)⟩

#print axioms Network.Source.split_finite
end Network.Source
