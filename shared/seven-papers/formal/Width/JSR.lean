import Width.JSRNorm
import Width.MatrixLimit
import Width.Loss
import Persistence.Attain
import ThetaGauge.Semialgebraic
import Mathlib.Topology.Metrizable.Basic

open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator BigOperators NNReal

namespace Width

variable {L I : Type} [Fintype L] [Nonempty L] [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in theorem matrixWord_const_smul (a : ℕ → Matrix I I ℝ) (c : ℝ) (n : ℕ) :
    matrixWord (fun j => c • a j) n = c^n • matrixWord a n := by
  induction n with
  | zero => simp [matrixWord]
  | succ n ih =>
    rw [matrixWord,matrixWord,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']

omit [Nonempty I] in theorem cone_coordinate_bound (G : ConeGauge I) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∀ i, x i ≤ K * G.V x := by
  obtain ⟨M,_,_,hb⟩ := G.unit_bounds
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx i
  by_cases h : x = 0
  · subst x
    have h0 : G.V 0 = 0 := by simpa using G.hom 0 0 le_rfl (fun _ => le_rfl)
    simp [h0]
  have hp := G.pos x hx h
  let u := (G.V x)⁻¹ • x
  have hu : u ∈ G.unit := by
    constructor
    · exact fun j => mul_nonneg (inv_nonneg.mpr hp.le) (hx j)
    · change G.V ((G.V x)⁻¹ • x) = _
      rw [G.hom _ _ (inv_nonneg.mpr hp.le) hx,inv_mul_cancel₀ hp.ne']
  have hi := ((hb u hu).1 i).2.trans (le_max_right (1 : ℝ) M)
  rw [show u i = x i / G.V x by simp [u,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]] at hi
  exact (div_le_iff₀ hp).mp hi

theorem operatorNorm_le_cone_value (G : ConeGauge I) {K : ℝ}
    (hb : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∀ i, x i ≤ K * G.V x)
    (P : Matrix I I ℝ) (hP : ∀ i j, 0 ≤ P i j) :
    ‖P‖ ≤ K * G.V (P *ᵥ (1 : I → ℝ)) := by
  have hrow (i : I) : (P *ᵥ (1 : I → ℝ)) i = ∑ j, P i j := by
    simp [Matrix.mulVec,dotProduct]
  have b := hb (P *ᵥ (1 : I → ℝ)) (fun i => by rw [hrow]; exact Finset.sum_nonneg (fun j _ => hP i j))
  rw [Matrix.linfty_opNorm_def]
  let f : I → ℝ≥0 := fun i => ∑ j, ‖P i j‖₊
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset I))
    Finset.univ_nonempty f
  change ((Finset.univ.sup f : ℝ≥0) : ℝ) ≤ _
  rw [he]
  simpa [f,NNReal.coe_sum,Real.norm_eq_abs,abs_of_nonneg (hP _ _),hrow] using b i

/-- A finite nonnegative matrix family with a semialgebraic monotone
    homogeneous extremal gauge attains its standard joint spectral radius. -/
theorem finite_attainment_jsr (A : L → Matrix I I ℝ)
    (hA : ∀ l i j, 0 ≤ A l i j) (G : ConeGauge I)
    (hpos : 0 < jointSpectralRadius A)
    (hG : ∀ l (x : I → ℝ), (∀ i, 0 ≤ x i) →
      G.V (A l *ᵥ x) ≤ jointSpectralRadius A * G.V x)
    (tests : Finset (MvPolynomial I ℝ))
    (hdesc : ∀ u ∈ G.unit, ∀ y,
      (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval u p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval u p)) → y ∈ G.unit) :
    ∃ (n : ℕ) (a : ℕ → L), 0 < n ∧
      realSpectralRadius (matrixWord (A ∘ a) n) = (jointSpectralRadius A)^n := by
  classical
  let r := jointSpectralRadius A
  let B : L → Matrix I I ℝ := fun l => r⁻¹ • A l
  have hb (l : L) (i j : I) : 0 ≤ B l i j :=
    mul_nonneg (inv_nonneg.mpr hpos.le) (hA l i j)
  have hbG (l : L) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) : G.V (B l *ᵥ x) ≤ G.V x := by
    have hn : ∀ i, 0 ≤ (A l *ᵥ x) i :=
      fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hA l i j) (hx j))
    change G.V ((r⁻¹ • A l) *ᵥ x) ≤ _
    rw [Matrix.smul_mulVec,G.hom _ _ (inv_nonneg.mpr hpos.le) hn]
    exact (mul_le_mul_of_nonneg_left (hG l x hx) (inv_nonneg.mpr hpos.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul])
  have hscale (a : ℕ → L) (n : ℕ) :
      matrixWord (B ∘ a) n = (r^n)⁻¹ • matrixWord (A ∘ a) n := by
    rw [← inv_pow]
    exact matrixWord_const_smul (A ∘ a) r⁻¹ n
  choose a ha using fun j : ℕ => maxProductNorm_attained A (j+1)
  let raw (j k : ℕ) := matrixWord (B ∘ a j) (min k (j+1)) *ᵥ (1 : I → ℝ)
  have hrn (j k : ℕ) (i : I) : 0 ≤ raw j k i := by
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (matrixWord_nonneg (B ∘ a j) (fun _ => hb _) _ i l) zero_le_one)
  have hterminal (j : ℕ) : 1 ≤ ‖matrixWord (B ∘ a j) (j+1)‖ := by
    rw [hscale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le _)),← ha]
    rw [← div_eq_inv_mul,le_div_iff₀ (pow_pos hpos _),one_mul]
    exact jointSpectralRadius_pow_le_max A _ (Nat.succ_pos _) hpos.le
  have hrne (j k : ℕ) : raw j k ≠ 0 := by
    intro h0
    have hz : matrixWord (B ∘ a j) (j+1) *ᵥ (1 : I → ℝ) = 0 := by
      rw [show j+1 = min k (j+1) + ((j+1)-min k (j+1)) by omega, matrixWord_add, ← Matrix.mulVec_mulVec]
      rw [show matrixWord (B ∘ a j) (min k (j+1)) *ᵥ (1 : I → ℝ) = 0 from h0,Matrix.mulVec_zero]
    obtain ⟨K,hK,hKb⟩ := cone_coordinate_bound G
    have h := (hterminal j).trans (operatorNorm_le_cone_value G hKb _ (matrixWord_nonneg _ (fun _ => hb _) _))
    have hzero : G.V 0 = 0 := by simpa using G.hom 0 0 le_rfl (fun _ => le_rfl)
    simp [hz,hzero] at h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) h
  have hp (j k : ℕ) : 0 < G.V (raw j k) := G.pos _ (hrn j k) (hrne j k)
  let v (j k : ℕ) : G.unit :=
    ⟨(G.V (raw j k))⁻¹ • raw j k, (fun i => mul_nonneg (inv_nonneg.mpr (hp j k).le) (hrn j k i)),
      by rw [G.hom _ _ (inv_nonneg.mpr (hp j k).le) (hrn j k),inv_mul_cancel₀ (hp j k).ne']⟩
  let b (j k : ℕ) := G.V (raw j (k+1)) / G.V (raw j k)
  have hstep (j k : ℕ) (hk : k < j+1) : B (a j k) *ᵥ raw j k = raw j (k+1) := by
    simp only [raw,min_eq_left hk.le,min_eq_left (Nat.succ_le_of_lt hk),matrixWord]
    rw [← Matrix.mulVec_mulVec]
    rfl
  have hbn (j k : ℕ) (hk : k < j+1) : b j k ≤ 1 := by
    apply (div_le_iff₀ (hp _ _)).mpr
    rw [one_mul, ← hstep j k hk]
    exact hbG _ _ (hrn _ _)
  have hvstep (j k : ℕ) (hk : k < j+1) : B (a j k) *ᵥ (v j k).val = b j k • (v j (k+1)).val := by
    simp only [v,Matrix.mulVec_smul,hstep j k hk,b,smul_smul]
    congr 1
    rw [div_eq_mul_inv,mul_comm (G.V (raw j (k+1))),mul_assoc,
      mul_inv_cancel₀ (hp j (k+1)).ne',mul_one]
  obtain ⟨K,hK,hKb⟩ := cone_coordinate_bound G
  have hterm (j : ℕ) : K⁻¹ ≤ G.V (raw j (j+1)) := by
    rw [← one_div,div_le_iff₀ hK,mul_comm]
    simpa only [raw,min_self] using (hterminal j).trans
      (operatorNorm_le_cone_value G hKb _ (matrixWord_nonneg _ (fun _ => hb _) _))
  have hsum (j : ℕ) :
      ∑ k ∈ Finset.range (j+1), (1-b j k) ≤ Real.log (G.V (1 : I → ℝ)) - Real.log K⁻¹ := by
    have h := compressed_residual_loss 1 (fun _ => 1) (fun k => G.V (raw j k)) (j+1) zero_lt_one (hp j)
    have h' : ∑ k ∈ Finset.range (j+1), (1-b j k) ≤ Real.log (G.V (1 : I → ℝ)) - Real.log (G.V (raw j (j+1))) := by
      simpa [b,normalizedFactor,raw,matrixWord] using h
    exact h'.trans (sub_le_sub_left (Real.log_le_log (inv_pos.mpr hK) (hterm j)) _)
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : CompactSpace G.unit := isCompact_iff_compactSpace.mp G.compact_unit
  let p (j : ℕ) (t : ℤ) : L × G.unit := (a j t.toNat, v j t.toNat)
  have hlim : Tendsto (fun j : ℕ => ((j : ℝ)+1)⁻¹ * ∑ k ∈ Finset.range (j+1), (1-b j k)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun j : ℕ => ((j : ℝ)+1)⁻¹ *
      (Real.log (G.V (1 : I → ℝ)) - Real.log K⁻¹)) ?_ ?_ ?_
    · exact fun j => mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (hbn j k (Finset.mem_range.mp hk))))
    · exact fun j => mul_le_mul_of_nonneg_left (hsum j) (inv_nonneg.mpr (by positivity))
    · have h : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp h).mul_const
        (Real.log (G.V (1 : I → ℝ)) - Real.log K⁻¹)
  have hkInf : Tendsto (fun j : ℕ => j+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop m).mono (fun j hj => hj.trans (Nat.le_succ j))
  obtain ⟨μ,hinv,hex⟩ := normalized_blocks_stationary atTop (fun _ : L => 1)
    (fun _ => Set.toFinite _) B (fun u : G.unit => u.val) continuous_subtypeVal
    (fun j : ℕ => j+1) (fun j => Nat.succ_pos j) hkInf
    p 1 1 (by simp) (by simp) b hbn
    (fun j k hk => by
      change B (a j (k : ℤ).toNat) *ᵥ (v j (k : ℤ).toNat).val =
        b j k • (v j ((k : ℤ)+1).toNat).val
      rw [Int.toNat_natCast,show ((k : ℤ)+1).toNat = k+1 by omega]
      exact hvstep j k hk)
    (by simpa using hlim)
  obtain ⟨n,w,u,hn,hu,he⟩ := Persistence.stationary_attainment G B hb hbG tests hdesc μ hinv hex
  refine ⟨n,w,hn,realSpectralRadius_eq_of_eigen_cone_bound G _ (matrixWord_nonneg _ (fun _ => hA _) _)
    (pow_nonneg hpos.le _) ?_ u hu ?_⟩
  · intro x hx
    clear hn he
    induction n with
    | zero => simp [matrixWord]
    | succ k ih =>
      rw [matrixWord,← Matrix.mulVec_mulVec,pow_succ']
      exact (hG _ _ (fun i => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (matrixWord_nonneg (A ∘ w) (fun _ => hA _) _ i j) (hx j)))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hpos.le)
  · rw [hscale, Matrix.smul_mulVec] at he
    have h := congrArg (fun x : I → ℝ => (r^n) • x) he
    have hec : r^n * (r^n)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos (show 0 < r from hpos) n).ne'
    rw [smul_smul,hec,one_smul] at h
    exact h

#print axioms finite_attainment_jsr





/-- The statement of 3212 with the semialgebraic unit-set hypothesis stated
    directly. The JSR is defined by finite-word maxima in the induced
    infinity norm and has the usual limit characterization. -/
theorem semialgebraic_finite_attainment_jsr (A : L → Matrix I I ℝ)
    (hA : ∀ l i j, 0 ≤ A l i j) (G : ConeGauge I)
    (hpos : 0 < jointSpectralRadius A)
    (hG : ∀ l (x : I → ℝ), (∀ i, 0 ≤ x i) →
      G.V (A l *ᵥ x) ≤ jointSpectralRadius A * G.V x)
    (hsemi : ThetaGauge.IsSemialgebraic G.unit) :
    ∃ (n : ℕ) (a : ℕ → L), 0 < n ∧
      realSpectralRadius (matrixWord (A ∘ a) n) = (jointSpectralRadius A)^n := by
  obtain ⟨tests,h⟩ := hsemi
  exact finite_attainment_jsr A hA G hpos hG tests (fun u hu y htest => (h y u htest).mpr hu)

#print axioms tendsto_jointSpectralRadius
#print axioms semialgebraic_finite_attainment_jsr

end Width
