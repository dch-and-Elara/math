import Network.CurveLaw

namespace Network

open Set Finset MeasureTheory MvPolynomial
open scoped _root_.Topology ENNReal
noncomputable section

/-- Each symbol has its own grid for its single curve parameter. -/
abbrev CurveParameterGrid (k N : ℕ) := Fin k → Fin N → ℝ

/-- The first coordinate of every curve symbol recovers its parameter label. -/
def curveGridBlock {m k N : ℕ} (a : Fin m → ℝ) (grid : CurveParameterGrid k N)
    (hg : ∀ j, Function.Injective (grid j)) : (Fin k → Fin N) ↪ Block (k*(m+1)) where
  toFun y := curveBlock a k (fun j => grid j (y j))
  inj' := by
    intro x y h
    have he := congrArg (curveParameters k) h
    simp only [curveParameters_block] at he
    funext j
    exact hg j (congrFun he j)

private theorem curve_uniform_probability {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Finset X) (hA : A.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset A) := ⟨by
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, hA.card_ne_zero]⟩

private theorem curve_label_product {k N : ℕ} (hN : 0 < N) :
    Measure.pi (fun _ : Fin k => Measure.uniformOfFinset (Finset.univ : Finset (Fin N))) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin k → Fin N)) := by
  classical
  have hA : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,mem_univ _⟩
  let _ := curve_uniform_probability _ hA
  apply Measure.pi_eq
  intro U _
  have he : ((Finset.univ : Finset (Fin k → Fin N)).filter (· ∈ Set.univ.pi U)) =
      Fintype.piFinset (fun i => Finset.univ.filter (· ∈ U i)) := by
    ext x
    simp [Set.mem_pi]
  simp_rw [Measure.uniformOfFinset_apply]
  rw [he, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_prod, Nat.cast_pow,
    div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, ENNReal.inv_pow]

private theorem curve_map_uniform {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X]
    (e : X ↪ Y) (A : Finset X) :
    (Measure.uniformOfFinset A).map e = Measure.uniformOfFinset (A.map e) := by
  classical
  ext T hT
  rw [Measure.map_apply (measurable_of_countable e) hT, Measure.uniformOfFinset_apply,
    Measure.uniformOfFinset_apply, Finset.filter_map, Finset.card_map, Finset.card_map]
  rfl

variable {s n m N : ℕ} {G : Topology s n} {L : SourceLayout G}
  {k : Fin s → ℕ} {b : Fin n → ℕ}

abbrev curveGridWidth (k : Fin s → ℕ) (m : ℕ) := fun i => k i*(m+1)

abbrev CurveGridEncoder (G : Topology s n) (L : SourceLayout G) (k : Fin s → ℕ) (m : ℕ)
    (b : Fin n → ℕ) := ∀ i, Block (curveGridWidth k m i) → WireBlock G L (curveGridWidth k m) b i

def curveGridGraph (a : Fin m → ℝ) (grid : ∀ i, CurveParameterGrid (k i) N)
    (hg : ∀ i j, Function.Injective (grid i j)) (enc : CurveGridEncoder G L k m b) (i : Fin s) :
    (Fin (k i) → Fin N) ↪ FormatGraphSpace (d := curveGridWidth k m) (b := b) G L i :=
  (curveGridBlock a (grid i) (hg i)).trans
    ⟨fun x => (x,enc i x), fun _ _ h => congrArg Prod.fst h⟩

def curveGridGraphSupport (a : Fin m → ℝ) (grid : ∀ i, CurveParameterGrid (k i) N)
    (hg : ∀ i j, Function.Injective (grid i j)) (enc : CurveGridEncoder G L k m b) (i : Fin s) :
    Finset (FormatGraphSpace (d := curveGridWidth k m) (b := b) G L i) :=
  Finset.univ.map (curveGridGraph a grid hg enc i)

theorem curveGridGraphSupport_card (a : Fin m → ℝ)
    (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
    (enc : CurveGridEncoder G L k m b) (i : Fin s) :
    (curveGridGraphSupport a grid hg enc i).card = N^(k i) := by
  simp [curveGridGraphSupport]

def curveGridGraphLaw (a : Fin m → ℝ) (grid : ∀ i, CurveParameterGrid (k i) N)
    (hg : ∀ i j, Function.Injective (grid i j)) (enc : CurveGridEncoder G L k m b) (i : Fin s) :
    Measure (FormatGraphSpace (d := curveGridWidth k m) (b := b) G L i) :=
  Measure.uniformOfFinset (curveGridGraphSupport a grid hg enc i)

theorem curveGridGraphSupport_nonempty (hN : 0 < N) (a : Fin m → ℝ)
    (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
    (enc : CurveGridEncoder G L k m b) (i : Fin s) :
    (curveGridGraphSupport a grid hg enc i).Nonempty :=
  ⟨curveGridGraph a grid hg enc i (fun _ => ⟨0,hN⟩), mem_map.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem curveGridGraphLaw_probability (hN : 0 < N) (a : Fin m → ℝ)
    (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
    (enc : CurveGridEncoder G L k m b) (i : Fin s) :
    IsProbabilityMeasure (curveGridGraphLaw a grid hg enc i) :=
  curve_uniform_probability _ (curveGridGraphSupport_nonempty hN a grid hg enc i)

def curveGridLabelLaw (k : Fin s → ℕ) (N : ℕ) : Measure ((i : Fin s) → Fin (k i) → Fin N) :=
  Measure.pi (fun i => Measure.pi (fun _ : Fin (k i) =>
    Measure.uniformOfFinset (Finset.univ : Finset (Fin N))))

theorem curve_grid_joint_map (hN : 0 < N) (a : Fin m → ℝ)
    (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
    (enc : CurveGridEncoder G L k m b) :
    (curveGridLabelLaw k N).map (fun y i => curveGridGraph a grid hg enc i (y i)) =
      Measure.pi (curveGridGraphLaw a grid hg enc) := by
  let label (i : Fin s) := Measure.pi (fun _ : Fin (k i) =>
    Measure.uniformOfFinset (Finset.univ : Finset (Fin N)))
  let e := curveGridGraph a grid hg enc
  have hmap (i : Fin s) : (label i).map (e i) = curveGridGraphLaw a grid hg enc i := by
    dsimp only [label,e]
    rw [curve_label_product hN, curve_map_uniform]
    rfl
  have (i : Fin s) : SigmaFinite ((label i).map (e i)) := by
    rw [hmap i]
    let _ := curveGridGraphLaw_probability hN a grid hg enc i
    infer_instance
  change (Measure.pi label).map (fun y i => e i (y i)) = _
  rw [Measure.pi_map_pi (fun i => (measurable_of_countable (e i)).aemeasurable)]
  exact congrArg Measure.pi (funext hmap)

/-- The same success event, expressed directly by the execution on independent
parameter labels. Only evaluations of the encoders on the finite grid enter. -/
theorem curve_grid_execution_success (hN : 0 < N) (a : Fin m → ℝ)
    (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
    (enc : CurveGridEncoder G L k m b) (f : Analog G (curveGridWidth k m) b)
    (hR : MeasurableSet (formatRelation G L f)) :
    (Measure.pi (curveGridGraphLaw a grid hg enc)).real (formatRelation G L f) =
      (curveGridLabelLaw k N).real {y |
        let x : Source (curveGridWidth k m) := fun i => curveGridBlock a (grid i) (hg i) (y i)
        ∀ v i (h : G.demand v = some i),
          run G (formatSeparate G L f enc) x v = wanted G h x} := by
  have hpre : (fun (y : (i : Fin s) → Fin (k i) → Fin N) i => curveGridGraph a grid hg enc i (y i))
      ⁻¹' formatRelation G L f = {y |
        let x : Source (curveGridWidth k m) := fun i => curveGridBlock a (grid i) (hg i) (y i)
        ∀ v i (h : G.demand v = some i),
          run G (formatSeparate G L f enc) x v = wanted G h x} :=
    Set.ext fun y =>
      format_relation_iff G L f enc (fun i => curveGridBlock a (grid i) (hg i) (y i))
  simp only [measureReal_def, ← curve_grid_joint_map hN a grid hg enc,
    Measure.map_apply (measurable_of_countable _) hR, hpre]

theorem curve_grid_legacy_law (a : Fin m → ℝ) (grid : Fin N → ℝ)
    (hg : Function.Injective grid) (enc : CurveGridEncoder G L (fun i => k i+1) m b) :
    curveGridGraphLaw a (fun _ _ => grid) (fun _ _ => hg) enc =
      formatCurveGridLaw G L k a grid hg enc := by
  funext i
  let raw := curveGridBlock a (k := k i+1) (fun _ => grid) (fun _ => hg)
  let e : Block ((k i+1)*(m+1)) ↪
      FormatGraphSpace (d := curveGridWidth (fun i => k i+1) m) (b := b) G L i :=
    ⟨fun x => (x,enc i x),fun _ _ h => congrArg Prod.fst h⟩
  calc
    _ = Measure.uniformOfFinset ((Finset.univ.map raw).map e) := by
      rw [Finset.map_map]
      rfl
    _ = _ := rfl

end
#print axioms curve_grid_execution_success
#print axioms curve_grid_legacy_law
end Network
