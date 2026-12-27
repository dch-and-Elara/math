import Network.SourceGrid

namespace Network.Source
open MeasureTheory

/-- The grid degenerates to one output if the whole range lies within one mesh. -/
theorem link_grid {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ M : ℕ, (↑(2*M+1 : ℕ) : ℝ) ≤ 1 + 4*R/η ∧
      ∀ c z, dist z c ≤ R → dist (gridValue c η (gridLabel M c η z)) z ≤ η := by
  by_cases h : R < η
  · refine ⟨0,by push_cast; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hR) hη.le],
      fun c z hz => ?_⟩
    have he : gridLabel 0 c η z = 0 := by apply Fin.ext; simp
    simpa [he,gridValue,dist_comm] using hz.trans h.le
  let M := ⌈R/η⌉₊
  have hm := Nat.ceil_lt_add_one (div_nonneg hR hη.le)
  have hh : 1 ≤ R/η := (one_le_div hη).mpr (not_lt.mp h)
  refine ⟨M,?_,fun c z hz => ?_⟩
  · unfold M
    push_cast
    rw [mul_div_assoc]
    linarith
  · have hM : R ≤ η*M := by rw [mul_comm]; exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
    rw [gridLabel_value M c z hη (hz.trans hM)]
    exact gridRound_error c z hη

theorem measurable_gridLabel {Ω : Type} [MeasurableSpace Ω] (M : ℕ) (η : ℝ)
    {c z : Ω → ℝ} (hc : Measurable c) (hz : Measurable z) :
    Measurable (fun x => gridLabel M (c x) η (z x)) := by
  let f (i : ℤ) : Fin (2*M+1) :=
    if h : 0 ≤ i ∧ i.toNat < 2*M+1 then ⟨i.toNat,h.2⟩ else 0
  exact (measurable_of_countable f).comp
    (((hz.sub hc).div_const η).floor.add_const (M:ℤ))

variable {K : Set ℝ} (T : SeparatedPartitions K) {d b : ℕ}

noncomputable def wireConstant := 16 * T.diameter / T.separation

set_option maxHeartbeats 1200000 in
theorem link_quantize (l m : ℕ) {E : Block d → Block b} {D : Block b → Block d}
    {u v : NNReal} (hE : LipschitzWith u E) (hD : LipschitzWith v D) (hv : 0 < v) :
    ∃ (Q : ℕ) (wire : Block d → Digits Q b)
      (out : (Fin d → Fin (T.size l)) × Digits Q b → Block d),
      0 < Q ∧ (Q:ℝ) ≤ 1 + wireConstant T * u * v * (1/T.lambda)^m ∧
      Measurable wire ∧ ∀ x, (∀ i, x i ∈ K) →
        dist (out (wordLabel (T.label l) x,wire x)) (D (E x)) ≤ atomGap T (l+m) / 4 := by
  classical
  let R := (u:ℝ) * (T.diameter*T.lambda^l)
  let η := atomGap T (l+m)/(4*v)
  have hv' : 0 < (v:ℝ) := hv
  have hl := T.lambda_pos
  have hs := T.separation_pos
  have hd := T.diameter_nonneg
  have hR : 0 ≤ R := by unfold R; positivity
  have hη : 0 < η := div_pos (atomGap_pos T _) (by positivity)
  obtain ⟨M,hM,hgrid⟩ := link_grid hR hη
  let c (z : Fin d → Fin (T.size l)) := E (fun i => cellWitness T l (z i))
  let C := wordLabel (d := d) (T.label l)
  let w (x : Block d) (i : Fin b) := gridLabel M (c (C x) i) η (E x i)
  let out (p : (Fin d → Fin (T.size l)) × Digits (2*M+1) b) :=
    D (fun i => gridValue (c p.1 i) η (p.2 i))
  refine ⟨2*M+1,w,out,Nat.succ_pos _,hM.trans_eq ?_,?_,fun x hx => ?_⟩
  · unfold R η atomGap wireConstant
    rw [pow_add,div_pow,one_pow]
    field_simp
    ring
  · have hc : Measurable (fun x => c (C x)) :=
      (measurable_of_finite c).comp (measurable_wordLabel (T.measurable_label _))
    exact Measurable.of_eval fun i => measurable_gridLabel M η ((measurable_pi_apply i).comp hc)
      ((measurable_pi_apply i).comp hE.continuous.measurable)
  · have hb : dist (E x) (c (C x)) ≤ R := by
      apply (hE.dist_le_mul _ _).trans
      apply mul_le_mul_of_nonneg_left _ u.coe_nonneg
      apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      exact T.diam_bound _ _ _ (hx i) (cellWitness_spec T (hx i) _).1
        (cellWitness_spec T (hx i) _).2.symm
    refine (hD.dist_le_mul _ _).trans ?_
    have he : (v:ℝ)*η = atomGap T (l+m) / 4 := by unfold η; field_simp
    rw [← he]
    apply mul_le_mul_of_nonneg_left _ hv'.le
    apply (dist_pi_le_iff hη.le).mpr
    exact fun i => hgrid _ _ ((dist_le_pi_dist _ _ i).trans hb)

#print axioms Network.Source.link_quantize
end Network.Source
