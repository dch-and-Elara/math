import Network.FormatCurveGrid
import Network.FormatGridModel

namespace Network

open Set Finset MeasureTheory MvPolynomial
open scoped _root_.Topology NNReal

private noncomputable def curveGridRaw {m k N : ℕ} (a : Fin m → ℝ) (grid : Fin N → ℝ)
    (hg : Function.Injective grid) : (Fin k → Fin N) ↪ Block (k*(m+1)) where
  toFun y j :=
    let ij := finProdFinEquiv.symm j
    formatCurve a (grid (y ij.1)) ij.2
  inj' := by
    intro x y he
    funext i
    apply hg
    simpa only [Equiv.symm_apply_apply, formatCurve_parameter] using
      congrFun he (finProdFinEquiv (i, 0))

/-- A thin polynomial sign set contains at most a fixed polynomial
    count times the size of a grid with one parameter omitted. -/
theorem format_curve_sign_grid {m k N D : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (hN : 0 < N) {l u : ℝ} (grid : Fin N → ℝ) (hg : Function.Injective grid)
    (hgu : ∀ j, grid j ∈ Icc l u)
    (F : Finset (MvPolynomial (Fin ((k+1)*(m+1))) ℝ)) {A : Set (Block ((k+1)*(m+1)))}
    (hF : FormatSignConditions F A) (hthin : interior A = ∅)
    (hD : ∀ p ∈ F, p.totalDegree ≤ D) :
    open Classical in
    (((univ : Finset (Fin (k+1) → Fin N)).map (curveGridRaw a grid hg)).filter (· ∈ A)).card ≤
      (F.erase 0).card * ((k+1)*(D+1)^(m+1)) * N^k := by
  classical
  let raw := curveGridRaw (k := k+1) a grid hg
  let Z (p : MvPolynomial (Fin ((k+1)*(m+1))) ℝ) :=
    (univ : Finset (Fin (k+1) → Fin N)).filter fun y => eval (raw y) p = 0
  have hZ (p) (hp : p ∈ F.erase 0) : (Z p).card ≤ (k+1)*(D+1)^(m+1)*N^k := by
    let e : Fin (k+1) × Fin (m+1) ≃ Fin ((k+1)*(m+1)) := finProdFinEquiv
    let q := renameEquiv ℝ e.symm p
    have hq : q ≠ 0 := fun he => (mem_erase.mp hp).1
      ((renameEquiv ℝ e.symm).injective (he.trans (map_zero _).symm))
    have hqD : q.totalDegree ≤ D := (totalDegree_renameEquiv e.symm p).le.trans (hD _ (mem_erase.mp hp).2)
    have he (y : Fin (k+1) → Fin N) :
        eval (fun ij : Fin (k+1) × Fin (m+1) => formatCurve a (grid (y ij.1)) ij.2) q = eval (raw y) p := by
      rw [show q = rename e.symm p from rfl, eval_rename]
      rfl
    simpa only [Z, he] using format_curve_product_grid_count a ha hN (fun _ => grid)
      (fun _ => hg) (fun _ => hgu) k q hq hqD
  rw [Finset.filter_map, Finset.card_map]
  calc
    _ ≤ ((F.erase 0).biUnion Z).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨p,hp,hn,hz⟩ := format_sign_zero_cover hF hthin (raw y) (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨hn,hp⟩,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    _ ≤ ∑ p ∈ F.erase 0, (Z p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ F.erase 0, (k+1)*(D+1)^(m+1)*N^k := Finset.sum_le_sum hZ
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_assoc]

/-- Thin semialgebraic projections receive zero mass under the actual
    independent product of vector symbols, given their polynomial signs. -/
theorem format_curve_product_sign_null {m k : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (F : Finset (MvPolynomial (Fin (k*(m+1))) ℝ)) {A : Set (Block (k*(m+1)))}
    (hF : FormatSignConditions F A) (hthin : interior A = ∅) :
    (Measure.pi (fun _ : Fin k => μ.map (formatCurve a)))
      {x | (fun j => let ij := finProdFinEquiv.symm j; x ij.1 ij.2) ∈ A} = 0 := by
  classical
  let e : Fin k × Fin (m+1) ≃ Fin (k*(m+1)) := finProdFinEquiv
  let ν := Measure.pi (fun _ : Fin k => μ.map (formatCurve a))
  let raw (x : Fin k → Block (m+1)) (j : Fin (k*(m+1))) := x (e.symm j).1 (e.symm j).2
  let Z (p : F.erase 0) : Set (Fin k → Block (m+1)) := {x | eval (raw x) p.val = 0}
  change ν {x | raw x ∈ A} = 0
  apply measure_mono_null (t := ⋃ p, Z p)
  · intro x hx
    obtain ⟨p,hp,hn,hz⟩ := format_sign_zero_cover hF hthin (raw x) hx
    exact mem_iUnion.mpr ⟨⟨p,mem_erase.mpr ⟨hn,hp⟩⟩,hz⟩
  · apply measure_iUnion_null
    intro p
    let q := renameEquiv ℝ e.symm p.val
    have hq : q ≠ 0 := fun he => (mem_erase.mp p.property).1
      ((renameEquiv ℝ e.symm).injective (he.trans (map_zero _).symm))
    have he (x : Fin k → Block (m+1)) : eval (fun ij : Fin k × Fin (m+1) => x ij.1 ij.2) q =
        eval (raw x) p.val := by rw [show q = rename e.symm p.val from rfl, eval_rename]; rfl
    simpa only [ν, Z, he] using format_curve_product_zero a ha μ hK hμ k q hq

#print axioms Network.format_curve_product_sign_null

variable {s n m N : ℕ} (G : Topology s n) (L : SourceLayout G) {b : Fin n → ℕ}
  (k : Fin s → ℕ)

private abbrev curveWidth (k : Fin s → ℕ) (m : ℕ) := fun i => (k i+1)*(m+1)

/-- Actual finite graph law, uniformly weighted over independent raw
    parameter tuples. The encoder is evaluated only on that finite grid. -/
noncomputable def formatCurveGridLaw (a : Fin m → ℝ) (grid : Fin N → ℝ)
    (hg : Function.Injective grid) (enc : ∀ i, Block (curveWidth k m i) → WireBlock G L (curveWidth k m) b i)
    (i : Fin s) : Measure (FormatGraphSpace (d := curveWidth k m) (b := b) G L i) := by
  classical
  let raw := curveGridRaw (k := k i+1) a grid hg
  exact Measure.uniformOfFinset ((univ.map raw).map
    ⟨fun x => (x,enc i x), fun _ _ h => congrArg Prod.fst h⟩)

/-- Fixed semialgebraic format below linear feasibility has a power-law
    exact-success obstruction on correlated-within-vector curve grids. -/
theorem format_curve_grid_network_bound (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    {l u : ℝ} (grid : Fin N → ℝ) (hN : 0 < N) (hg : Function.Injective grid)
    (hgu : ∀ j, grid j ∈ Icc l u)
    (enc : ∀ i, Block (curveWidth k m i) → WireBlock G L (curveWidth k m) b i)
    (f : Analog G (curveWidth k m) b) (T : FormatCellTheory
      (FormatGraphSpace (d := curveWidth k m) (b := b) G L)) (P : FormatProjectionTheory G L f T)
    (hno : ¬ ∃ g : Linear G (curveWidth k m) b, Exact G univ (fun v => g v))
    {c C p q η : ℝ} (hc : 0 < c) (hpq : 0 < p+q) (hη : 0 < η)
    (E : ∀ i, Set (FormatGraphSpace (d := curveWidth k m) (b := b) G L i))
    (hE : univ.pi E ⊆ formatRelation G L f)
    (hMass : ∀ i, c*η^p ≤ (formatCurveGridLaw G L k a grid hg enc i).real (E i))
    (hChoice : ∀ i, (interior (Prod.fst '' E i)).Nonempty →
      ∃ g, P.Section i g ∧ ∀ x ∈ interior (Prod.fst '' E i), (x,g x) ∈ E i)
    (F : ∀ i, Finset (MvPolynomial (Fin (curveWidth k m i)) ℝ)) (D : ℕ)
    (hF : ∀ i, FormatSignConditions (F i) (Prod.fst '' E i)) (hD : ∀ i r, r ∈ F i → r.totalDegree ≤ D)
    (hSize : ∀ i, ((F i).erase 0).card * (((k i+1)*(D+1)^(m+1) : ℕ) : ℝ) ≤ C*η^(-q)) :
    η ≤ (C/c) ^ (p+q)⁻¹ * (N:ℝ) ^ (-(p+q)⁻¹) := by
  classical
  have hthin : ∃ i, interior (Prod.fst '' E i) = ∅ := by
    by_contra! hfull
    have hn (i : Fin s) : (interior (Prod.fst '' E i)).Nonempty := hfull i
    choose g hg' hsect using fun i => hChoice i (hn i)
    exact hno (format_rectangle_linear G L f E hE g (fun i => interior (Prod.fst '' E i))
      (fun _ => isOpen_interior) hn hsect (P.regular g hg'))
  obtain ⟨i, hi⟩ := hthin
  let raw := curveGridRaw (k := k i+1) a grid hg
  let B := (univ : Finset (Fin (k i+1) → Fin N)).map raw
  let e : Block (curveWidth k m i) ↪ FormatGraphSpace (d := curveWidth k m) (b := b) G L i :=
    ⟨fun x => (x,enc i x), fun _ _ h => congrArg Prod.fst h⟩
  have hsub : ((B.map e).filter (· ∈ E i)).card ≤ (B.filter (· ∈ Prod.fst '' E i)).card := by
    rw [Finset.filter_map, Finset.card_map]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxB,hxE⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxB,⟨e x,hxE,rfl⟩⟩
  have hcount := hsub.trans (format_curve_sign_grid a ha hN grid hg hgu (F i) (hF i) hi (hD i))
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  apply format_power_success_bound hN' hη hc hpq
  apply (hMass i).trans
  rw [show formatCurveGridLaw G L k a grid hg enc i = Measure.uniformOfFinset (B.map e) from rfl,
    measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hcard : (B.map e).card = N^(k i+1) := by simp [B]
  rw [hcard]
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  have hcast : (((B.map e).filter (· ∈ E i)).card:ℝ) ≤
      ((F i).erase 0).card * ((((k i+1)*(D+1)^(m+1) : ℕ)) : ℝ) * (N:ℝ)^(k i) := by
    exact_mod_cast hcount
  calc
    _ ≤ _ := hcast
    _ ≤ (C*η^(-q))*(N:ℝ)^(k i) := mul_le_mul_of_nonneg_right (hSize i) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

#print axioms Network.format_curve_sign_grid
#print axioms Network.format_curve_grid_network_bound

end Network
