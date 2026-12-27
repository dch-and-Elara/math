import Network.FormatCurveRoots
import Network.FormatRawLaws

namespace Network

open Set Finset MvPolynomial MeasureTheory

private theorem split_coeff {σ τ : Type} (p : MvPolynomial (σ ⊕ τ) ℝ)
    (k : σ →₀ ℕ) (j : τ →₀ ℕ) :
    ((sumRingEquiv ℝ σ τ p).coeff k).coeff j = p.coeff (k.sumElim j) := by
  change ((AddMonoidAlgebra.curryRingEquiv
    (AddMonoidAlgebra.mapDomainRingEquiv ℝ Finsupp.sumFinsuppAddEquivProdFinsupp p)).coeff k).coeff j = _
  change (AddMonoidAlgebra.mapDomainRingEquiv ℝ Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff (k,j) = _
  rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  rfl

private theorem split_degrees {σ τ : Type} [Fintype σ] [Fintype τ]
    (p : MvPolynomial (σ ⊕ τ) ℝ) {D : ℕ} (hp : p.totalDegree ≤ D) :
    (∀ k, ((sumRingEquiv ℝ σ τ p).coeff k).totalDegree ≤ D) ∧
    (∀ x : τ → ℝ, (MvPolynomial.map (eval x) (sumRingEquiv ℝ σ τ p)).totalDegree ≤ D) := by
  classical
  let q := sumRingEquiv ℝ σ τ p
  have hb (k : σ →₀ ℕ) (j : τ →₀ ℕ) (h : (q.coeff k).coeff j ≠ 0) :
      (∑ i, k i) + (∑ i, j i) ≤ D := by
    have hs := le_totalDegree (p := p) (mem_support_iff.mpr ((split_coeff p k j) ▸ h))
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hs
    simpa only [Finsupp.sumElim_inl, Finsupp.sumElim_inr] using hs.trans hp
  constructor
  · intro k
    apply Finset.sup_le
    intro j hj
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Nat.le_add_left _ _).trans (hb k j (mem_support_iff.mp hj))
  · intro x
    apply Finset.sup_le
    intro k hk
    have hq : q.coeff k ≠ 0 := mem_support_iff.mp (support_map_subset _ _ hk)
    obtain ⟨j,hj⟩ := support_nonempty.mpr hq
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Nat.le_add_right _ _).trans (hb k j (mem_support_iff.mp hj))

private theorem split_eval {σ τ : Type} (p : MvPolynomial (σ ⊕ τ) ℝ)
    (z : σ → ℝ) (x : τ → ℝ) :
    eval z (MvPolynomial.map (eval x) (sumRingEquiv ℝ σ τ p)) = eval (Sum.elim z x) p := by
  rw [eval_map]
  have h : (eval₂Hom (eval x) z).comp (sumRingEquiv ℝ σ τ).toRingHom = eval (Sum.elim z x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp
  exact DFunLike.congr_fun h p

private def splitVariables (d m : ℕ) :
    Fin (d+1) × Fin (m+1) ≃ Fin (m+1) ⊕ (Fin d × Fin (m+1)) where
  toFun x := Fin.cases (Sum.inl x.2) (fun i => Sum.inr (i,x.2)) x.1
  invFun := Sum.elim (fun j => (0,j)) (fun ij => (ij.1.succ,ij.2))
  left_inv := by rintro ⟨i,j⟩; exact Fin.cases rfl (fun _ => rfl) i
  right_inv := by intro x; cases x <;> rfl

/-- Root count for a polynomial in the full raw coordinates of the product
    of independent a-point parameter grids. The grids may differ by coordinate. -/
theorem format_curve_product_grid {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    {N D : ℕ} {l u : ℝ} (grid : ℕ → Fin N → ℝ)
    (hinj : ∀ i, Function.Injective (grid i)) (hgrid : ∀ i j, grid i j ∈ Icc l u)
    (d : ℕ) (p : MvPolynomial (Fin d × Fin (m+1)) ℝ) (hp : p ≠ 0)
    (hD : p.totalDegree ≤ D) :
    ((univ : Finset (Fin d → Fin N)).filter (fun y =>
      eval (fun ij => formatCurve a (grid ij.1 (y ij.1)) ij.2) p = 0)).card * N ≤
      d * ((D+1)^(m+1)) * N^d := by
  classical
  let C := (D+1)^(m+1)
  induction d generalizing grid with
  | zero =>
    have h (x : Fin 0 → Fin N) :
        eval (fun ij => formatCurve a (grid ij.1 (x ij.1)) ij.2) p ≠ 0 := by
      have : IsEmpty (Fin 0 × Fin (m+1)) := ⟨fun ij => ij.1.elim0⟩
      rw [eq_C_of_isEmpty p, eval_C]
      exact fun he => hp (by rw [eq_C_of_isEmpty p, he, C_0])
    simp [h]
  | succ d ih =>
    let e := splitVariables d m
    let P := renameEquiv ℝ e p
    let Q := sumRingEquiv ℝ (Fin (m+1)) (Fin d × Fin (m+1)) P
    have hP : P ≠ 0 := fun h => hp ((renameEquiv ℝ e).injective (h.trans (map_zero _).symm))
    have hQ : Q ≠ 0 := fun h => hP ((sumRingEquiv ℝ _ _).injective (h.trans (map_zero _).symm))
    have hPD : P.totalDegree ≤ D := (totalDegree_renameEquiv e p).le.trans hD
    obtain ⟨k,hk⟩ := support_nonempty.mpr hQ
    let U (y : Fin d → Fin N) (ij : Fin d × Fin (m+1)) :=
      formatCurve a (grid (ij.1.val+1) (y ij.1)) ij.2
    let P' (y : Fin d → Fin N) := MvPolynomial.map (eval (U y)) Q
    let Tail := (univ : Finset (Fin d → Fin N))
    let Bad := Tail.filter fun y => eval (U y) (Q.coeff k) = 0
    have hbad : Bad.card * N ≤ d*C*N^d := by
      apply ih (fun i => grid (i+1)) (fun i => hinj (i+1)) (fun i => hgrid (i+1))
        (Q.coeff k) (mem_support_iff.mp hk) ((split_degrees P hPD).1 k)
    let Z := (univ : Finset (Fin (d+1) → Fin N)).filter (fun y =>
      eval (fun ij => formatCurve a (grid ij.1 (y ij.1)) ij.2) p = 0)
    let fiber (y : Fin d → Fin N) := Z.filter fun z => (fun j => z j.succ) = y
    have hsum : Z.card = ∑ y ∈ Tail, (fiber y).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    have hf (y : Fin d → Fin N) {z} (hz : z ∈ fiber y) :
        eval (formatCurve a (grid 0 (z 0))) (P' y) = 0 := by
      obtain ⟨hz,hzy⟩ := mem_filter.mp hz
      have hE := split_eval P (formatCurve a (grid 0 (z 0))) (U y)
      rw [show eval (formatCurve a (grid 0 (z 0))) (P' y) = _ from hE,
        show P = rename e p from rfl, eval_rename]
      have he : Sum.elim (formatCurve a (grid 0 (z 0))) (U y) ∘ e =
          fun (ij : Fin (d+1) × Fin (m+1)) => formatCurve a (grid ij.1 (z ij.1)) ij.2 := by
        funext ij
        obtain ⟨i,j⟩ := ij
        refine Fin.cases ?_ (fun i => ?_) i
        · rfl
        · change formatCurve a (grid (i.val+1) (y i)) j = formatCurve a (grid (i.val+1) (z i.succ)) j
          rw [congrFun hzy i]
      rw [he]
      exact (mem_filter.mp hz).2
    have hhead (y : Fin d → Fin N) : Function.Injective (fun z : fiber y => z.val 0) := by
      intro v w h
      apply Subtype.ext
      funext i
      refine Fin.cases h (fun j => ?_) i
      exact (congrFun (mem_filter.mp v.property).2 j).trans
        (congrFun (mem_filter.mp w.property).2 j).symm
    have hh (y : Fin d → Fin N) : (fiber y).card ≤ C + if y ∈ Bad then N else 0 := by
      by_cases hy : y ∈ Bad
      · simp only [hy, ite_true]
        have hc := Fintype.card_le_of_injective _ (hhead y)
        simp only [Fintype.card_coe, Fintype.card_fin] at hc
        exact hc.trans (Nat.le_add_left _ _)
      · simp only [hy, ite_false, add_zero]
        have hn : P' y ≠ 0 := by
          intro he
          apply hy
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          rw [← coeff_map, show MvPolynomial.map (eval (U y)) Q = P' y from rfl, he]
          simp
        let Roots := Icc l u ∩ {t | eval (formatCurve a t) (P' y) = 0}
        have hcard := format_curve_polynomial_root_count a ha (P' y) hn ((split_degrees P hPD).2 _) l u
        let f (z : fiber y) : Roots := ⟨grid 0 (z.val 0), hgrid 0 _, hf y z.property⟩
        have hfin : Roots.Finite := by
          obtain ⟨han,hne⟩ := format_curve_pullback a ha (P' y) hn
          exact format_analytic_finite_zeros han hne isCompact_Icc
        let := hfin.fintype
        have hc := Fintype.card_le_of_injective f (fun _ _ h => hhead y (hinj 0 (congrArg Subtype.val h)))
        rw [Fintype.card_coe, Set.fintypeCard_eq_ncard] at hc
        exact hc.trans (hcard.trans (Nat.sub_le _ _))
    have hs : Z.card ≤ C*N^d + Bad.card*N := by
      calc
        _ = ∑ y ∈ Tail, (fiber y).card := hsum
        _ ≤ ∑ y ∈ Tail, (C + if y ∈ Bad then N else 0) := Finset.sum_le_sum fun y _ => hh y
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, show Tail.filter (· ∈ Bad) = Bad from by ext y; simp [Tail]]
          simp [Tail, mul_comm]
    calc
      Z.card * N ≤ (C*N^d + Bad.card*N)*N := Nat.mul_le_mul_right _ hs
      _ ≤ (C*N^d + d*C*N^d)*N := Nat.mul_le_mul_right _ (Nat.add_le_add_left hbad _)
      _ = _ := by rw [pow_succ]; ring

/-- The product grid estimate with the common positive grid size cancelled. -/
theorem format_curve_product_grid_count {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    {N D : ℕ} (hN : 0 < N) {l u : ℝ} (grid : ℕ → Fin N → ℝ)
    (hinj : ∀ i, Function.Injective (grid i)) (hgrid : ∀ i j, grid i j ∈ Icc l u)
    (d : ℕ) (p : MvPolynomial (Fin (d+1) × Fin (m+1)) ℝ) (hp : p ≠ 0)
    (hD : p.totalDegree ≤ D) :
    ((univ : Finset (Fin (d+1) → Fin N)).filter (fun y =>
      eval (fun ij => formatCurve a (grid ij.1 (y ij.1)) ij.2) p = 0)).card ≤
      (d+1) * ((D+1)^(m+1)) * N^d := by
  apply (Nat.mul_le_mul_right_iff hN).mp
  simpa only [pow_succ, mul_assoc] using format_curve_product_grid a ha grid hinj hgrid (d+1) p hp hD

#print axioms Network.format_curve_product_grid
#print axioms Network.format_curve_product_grid_count

/-- Products of the actual curve law kill every nonzero polynomial's
    zero set, even though each raw vector is supported on a curve. -/
theorem format_curve_product_zero {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (d : ℕ) (p : MvPolynomial (Fin d × Fin (m+1)) ℝ) (hp : p ≠ 0) :
    (Measure.pi (fun _ : Fin d => μ.map (formatCurve a)))
      {x | eval (fun ij => x ij.1 ij.2) p = 0} = 0 := by
  classical
  let ν := μ.map (formatCurve a)
  have hm : Measurable (formatCurve a) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_id
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.map_apply hm MeasurableSet.univ]⟩
  induction d with
  | zero =>
    have : IsEmpty (Fin 0 × Fin (m+1)) := ⟨fun ij => ij.1.elim0⟩
    have hpC : p = C (p.coeff 0) := eq_C_of_isEmpty p
    have hC : p.coeff 0 ≠ 0 := fun h => hp (hpC.trans (h ▸ C_0))
    have hzero : ({x : Fin 0 → Block (m+1) | eval (fun ij => x ij.1 ij.2) p = 0} : Set _) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change eval (fun ij => x ij.1 ij.2) p = 0 at hx
      rw [hpC, eval_C] at hx
      exact hC hx
    rw [hzero, measure_empty]
  | succ d ih =>
    let e := splitVariables d m
    let P := renameEquiv ℝ e p
    let Q := sumRingEquiv ℝ (Fin (m+1)) (Fin d × Fin (m+1)) P
    have hP : P ≠ 0 := fun h => hp ((renameEquiv ℝ e).injective (h.trans (map_zero _).symm))
    have hQ : Q ≠ 0 := fun h => hP ((sumRingEquiv ℝ _ _).injective (h.trans (map_zero _).symm))
    obtain ⟨k,hk⟩ := support_nonempty.mpr hQ
    let Z : Set (Fin (d+1) → Block (m+1)) := {x | eval (fun ij => x ij.1 ij.2) p = 0}
    have hZ : MeasurableSet Z := (isClosed_eq (p.continuous_eval.comp
      (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))) continuous_const).measurableSet
    let π := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Block (m+1)) 0
    let T := π.symm ⁻¹' Z
    have hTm : MeasurableSet T := π.symm.measurable hZ
    have hpre : π ⁻¹' T = Z := by ext x; simp [T]
    change (Measure.pi (fun _ : Fin (d+1) => ν)) Z = 0
    rw [← hpre, ← Measure.map_apply π.measurable hTm,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => ν) 0).map_eq, Measure.prod_apply_symm hTm]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hb : ∀ᵐ y ∂Measure.pi (fun _ : Fin d => ν), eval (fun ij => y ij.1 ij.2) (Q.coeff k) ≠ 0 :=
      ae_iff.mpr (by simpa only [not_not] using ih (Q.coeff k) (mem_support_iff.mp hk))
    filter_upwards [hb] with y hy
    let U (ij : Fin d × Fin (m+1)) := y ij.1 ij.2
    let R := MvPolynomial.map (eval U) Q
    have hR : R ≠ 0 := by
      intro h
      apply hy
      change eval U (Q.coeff k) = 0
      rw [← coeff_map, show MvPolynomial.map (eval U) Q = R from rfl, h]
      simp
    have hZ' : (fun w => (w,y)) ⁻¹' T = {z | eval z R = 0} := by
      ext z
      have h : Sum.elim z U ∘ e =
          fun ij => Fin.cons (α := fun _ => Block (m+1)) z y ij.1 ij.2 := by
        funext ij
        obtain ⟨i,j⟩ := ij
        exact Fin.cases rfl (fun _ => rfl) i
      have hs : eval z R = eval (fun ij => Fin.cons (α := fun _ => Block (m+1)) z y ij.1 ij.2) p := by
        calc
          _ = eval (Sum.elim z U) P := split_eval P z U
          _ = _ := by rw [show P = rename e p from rfl, eval_rename, h]
      have hπ : π.symm (z,y) = Fin.cons (α := fun _ => Block (m+1)) z y := by
        simp only [π, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero, Fin.zero_succAbove]
        rfl
      change (π.symm (z,y) ∈ Z) ↔ eval z R = 0
      rw [hπ, hs]
      rfl
    rw [hZ']
    exact format_curve_pushforward_zero a ha R hR μ hK hμ

#print axioms Network.format_curve_product_zero

end Network
