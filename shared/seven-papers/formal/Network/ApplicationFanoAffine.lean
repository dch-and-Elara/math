import Network.ApplicationFanoTame
import Network.FormatConeCode

namespace Network

open Set

/-- Finite min/max expressions in real affine functions. The predicates
    are scalar-coordinatewise, and each expression is continuous and
    affine on a finite polyhedral refinement. -/
inductive ApplicationFanoLatticeAffine {X : Type} [AddCommGroup X] [Module ℝ X] : (X → ℝ) → Prop
  | affine (f : X →ₗ[ℝ] ℝ) (c : ℝ) : ApplicationFanoLatticeAffine (fun x => f x + c)
  | inf {f g : X → ℝ} : ApplicationFanoLatticeAffine f → ApplicationFanoLatticeAffine g →
      ApplicationFanoLatticeAffine (fun x => min (f x) (g x))
  | sup {f g : X → ℝ} : ApplicationFanoLatticeAffine f → ApplicationFanoLatticeAffine g →
      ApplicationFanoLatticeAffine (fun x => max (f x) (g x))

namespace ApplicationFanoLatticeAffine

variable {X : Type} [AddCommGroup X] [Module ℝ X]

private theorem const (c : ℝ) : ApplicationFanoLatticeAffine (fun _ : X => c) := by
  simpa using (affine (0 : X →ₗ[ℝ] ℝ) c)

/-- A closed polyhedral cell is described by finitely many weak affine
    inequalities. Cells in a cover may meet along their boundaries. -/
def ClosedPolyhedron (C : Set X) : Prop :=
  ∃ (n : ℕ) (a : Fin n → X →ₗ[ℝ] ℝ) (b : Fin n → ℝ), C = {x | ∀ i, a i x ≤ b i}

/-- A finite polyhedral cover on each member of which the scalar map
    agrees with one affine function. -/
def PiecewiseAffine (f : X → ℝ) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set X) (a : Fin n → X →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
    (⋃ i, C i) = univ ∧ ∀ i, ClosedPolyhedron (C i) ∧ EqOn f (fun x => a i x+b i) (C i)

private theorem poly_inter {C E : Set X} (hC : ClosedPolyhedron C) (hE : ClosedPolyhedron E) :
    ClosedPolyhedron (C ∩ E) := by
  obtain ⟨n,a,b,rfl⟩ := hC
  obtain ⟨m,c,e,rfl⟩ := hE
  let z : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  refine ⟨n+m,(Sum.elim a c) ∘ z.symm,(Sum.elim b e) ∘ z.symm,?_⟩
  ext x
  simp only [mem_inter_iff,mem_ofPred_eq,Function.comp_apply]
  constructor
  · rintro ⟨hx,hy⟩ j
    cases z.symm j with
    | inl i => exact hx i
    | inr i => exact hy i
  · intro h
    exact ⟨fun i => by simpa using h (z (.inl i)),fun i => by simpa using h (z (.inr i))⟩

private theorem poly_halfspace (a : X →ₗ[ℝ] ℝ) (b : ℝ) :
    ClosedPolyhedron {x | a x ≤ b} := by
  refine ⟨1,fun _ => a,fun _ => b,?_⟩
  ext x
  exact ⟨fun h _ => h,fun h => h 0⟩

private theorem orderedPieces {f g : X → ℝ} (hf : PiecewiseAffine f) (hg : PiecewiseAffine g)
    (k : ℝ → ℝ → ℝ) (chooseMin : Bool)
    (kle : ∀ x y, x ≤ y → k x y = if chooseMin then x else y)
    (kge : ∀ x y, y ≤ x → k x y = if chooseMin then y else x) :
    PiecewiseAffine (fun x => k (f x) (g x)) := by
  obtain ⟨n,C,a,b,hC,hf⟩ := hf
  obtain ⟨m,E,c,e,hE,hg⟩ := hg
  let I := (Fin n × Fin m) ⊕ (Fin n × Fin m)
  let z : I ≃ Fin (n*m+n*m) := (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let low (p : Fin n × Fin m) : Set X :=
    (C p.1 ∩ E p.2) ∩ {x | (a p.1 - c p.2) x ≤ e p.2 - b p.1}
  let high (p : Fin n × Fin m) : Set X :=
    (C p.1 ∩ E p.2) ∩ {x | (c p.2 - a p.1) x ≤ b p.1 - e p.2}
  let U := Sum.elim low high
  let A : I → X →ₗ[ℝ] ℝ := Sum.elim (fun p => if chooseMin then a p.1 else c p.2)
    (fun p => if chooseMin then c p.2 else a p.1)
  let B : I → ℝ := Sum.elim (fun p => if chooseMin then b p.1 else e p.2)
    (fun p => if chooseMin then e p.2 else b p.1)
  refine ⟨_,U ∘ z.symm,A ∘ z.symm,B ∘ z.symm,?_ ,?_⟩
  · apply eq_univ_of_forall
    intro x
    have hxC : x ∈ ⋃ i, C i := hC.symm ▸ mem_univ x
    have hxE : x ∈ ⋃ i, E i := hE.symm ▸ mem_univ x
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxC
    obtain ⟨j,hj⟩ := mem_iUnion.mp hxE
    rcases le_total (f x) (g x) with h | h
    · refine mem_iUnion.mpr ⟨z (.inl (i,j)),?_⟩
      simpa [U,low,hi,hj] using
        (show (a i - c j) x ≤ e j-b i from by
          rw [(hf i).2 hi,(hg j).2 hj] at h
          simp only [LinearMap.sub_apply]
          linarith only [h])
    · refine mem_iUnion.mpr ⟨z (.inr (i,j)),?_⟩
      simpa [U,high,hi,hj] using
        (show (c j-a i) x ≤ b i-e j from by
          rw [(hf i).2 hi,(hg j).2 hj] at h
          simp only [LinearMap.sub_apply]
          linarith only [h])
  · intro t
    change ClosedPolyhedron (U (z.symm t)) ∧
      EqOn (fun x => k (f x) (g x)) (fun x => A (z.symm t) x + B (z.symm t)) (U (z.symm t))
    cases z.symm t with
    | inl p =>
      refine ⟨poly_inter (poly_inter (hf p.1).1 (hg p.2).1) (poly_halfspace _ _),?_⟩
      intro x hx
      change x ∈ low p at hx
      change k (f x) (g x) = A (.inl p) x + B (.inl p)
      rw [kle _ _ ?_]
      cases chooseMin <;> simp [A,B,(hf p.1).2 hx.1.1,(hg p.2).2 hx.1.2]
      rw [(hf p.1).2 hx.1.1,(hg p.2).2 hx.1.2]
      have h := hx.2
      change (a p.1-c p.2) x ≤ e p.2-b p.1 at h
      simp only [LinearMap.sub_apply] at h
      linarith only [h]
    | inr p =>
      refine ⟨poly_inter (poly_inter (hf p.1).1 (hg p.2).1) (poly_halfspace _ _),?_⟩
      intro x hx
      change x ∈ high p at hx
      change k (f x) (g x) = A (.inr p) x + B (.inr p)
      rw [kge _ _ ?_]
      cases chooseMin <;> simp [A,B,(hf p.1).2 hx.1.1,(hg p.2).2 hx.1.2]
      rw [(hf p.1).2 hx.1.1,(hg p.2).2 hx.1.2]
      have h := hx.2
      change (c p.2-a p.1) x ≤ b p.1-e p.2 at h
      simp only [LinearMap.sub_apply] at h
      linarith only [h]

theorem piecewiseAffine {f : X → ℝ} (hf : ApplicationFanoLatticeAffine f) : PiecewiseAffine f := by
  induction hf with
  | affine a b =>
    refine ⟨1,fun _ => univ,fun _ => a,fun _ => b,?_ ,fun _ => ⟨?_,fun _ _ => rfl⟩⟩
    · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩
    · exact ⟨0,fun _ => 0,fun _ => 0,by simp⟩
  | inf _ _ ihf ihg =>
    exact orderedPieces ihf ihg min true (fun _ _ => min_eq_left) (fun _ _ => min_eq_right)
  | sup _ _ ihf ihg =>
    exact orderedPieces ihf ihg max false (fun _ _ => max_eq_right) (fun _ _ => max_eq_left)

theorem continuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : X → ℝ} (hf : ApplicationFanoLatticeAffine f) : Continuous f := by
  induction hf with
  | affine f c => exact f.continuous_of_finiteDimensional.add continuous_const
  | inf _ _ ihf ihg => exact ihf.min ihg
  | sup _ _ ihf ihg => exact ihf.max ihg

private theorem nonneg_affine_post {f : X → ℝ} (hf : ApplicationFanoLatticeAffine f)
    (a c : ℝ) (ha : 0 ≤ a) : ApplicationFanoLatticeAffine (fun x => c+a*f x) := by
  have hm : Monotone (fun y : ℝ => c+a*y) := fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h ha) c
  induction hf with
  | affine f t =>
    convert affine (a • f) (c+a*t) using 1
    ext x
    simp [mul_add]
    ring
  | inf _ _ ihf ihg => simpa only [hm.map_min] using ihf.inf ihg
  | sup _ _ ihf ihg => simpa only [hm.map_max] using ihf.sup ihg

private theorem finsetMin {ι : Type} (U : Finset ι) (hU : U.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ U, ApplicationFanoLatticeAffine (f i)) :
    ApplicationFanoLatticeAffine (fun x => U.inf' hU (fun i => f i x)) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hU).elim
  | insert i U hi ih =>
    by_cases h : U.Nonempty
    · simpa only [Finset.inf'_insert h] using
        (hf i (Finset.mem_insert_self _ _)).inf
          (ih h (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      simpa using hf i (Finset.mem_insert_self _ _)

private theorem finsetMax {ι : Type} (U : Finset ι) (hU : U.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ U, ApplicationFanoLatticeAffine (f i)) :
    ApplicationFanoLatticeAffine (fun x => U.sup' hU (fun i => f i x)) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hU).elim
  | insert i U hi ih =>
    by_cases h : U.Nonempty
    · simpa only [Finset.sup'_insert h] using
        (hf i (Finset.mem_insert_self _ _)).sup
          (ih h (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      simpa using hf i (Finset.mem_insert_self _ _)

private theorem realDist (f : X →ₗ[ℝ] ℝ) (y : ℝ) :
    ApplicationFanoLatticeAffine (fun x => dist (f x) y) := by
  convert (affine f (-y)).sup (affine (-f) y) using 1
  ext x
  rw [Real.dist_eq,abs_eq_max_neg]
  congr 1; simp [sub_eq_add_neg]; ring

private theorem piDist {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, PseudoMetricSpace (Y i)]
    (f : X → ∀ i, Y i) (y : ∀ i, Y i)
    (h : ∀ i, ApplicationFanoLatticeAffine (fun x => dist (f x i) (y i))) :
    ApplicationFanoLatticeAffine (fun x => dist (f x) y) := by
  classical
  let a : Option ι → X → ℝ := fun i x => i.elim 0 (fun j => dist (f x j) (y j))
  let U : Finset (Option ι) := Finset.univ
  have hU : U.Nonempty := ⟨none,Finset.mem_univ _⟩
  have ha (i : Option ι) : ApplicationFanoLatticeAffine (a i) := by
    cases i with
    | none => exact const 0
    | some i => exact h i
  have he (x : X) : dist (f x) y = U.sup' hU (fun i => a i x) := by
    have h0 : 0 ≤ U.sup' hU (fun i => a i x) :=
      Finset.le_sup' (fun i => a i x) (show none ∈ U from Finset.mem_univ _)
    apply le_antisymm ((dist_pi_le_iff h0).mpr fun i =>
      Finset.le_sup' (fun i => a i x) (show some i ∈ U from Finset.mem_univ _))
    apply Finset.sup'_le
    intro i _
    cases i with
    | none => exact dist_nonneg
    | some i => exact dist_le_pi_dist (f x) y i
  simpa only [he] using finsetMax U hU a (fun i _ => ha i)

private theorem cone {X : Type} [AddCommGroup X] [Module ℝ X] [PseudoMetricSpace X]
    (h : ∀ y : X, ApplicationFanoLatticeAffine (fun x => dist x y)) (Q : FormatClippedCones X) :
    ApplicationFanoLatticeAffine Q.eval := by
  change ApplicationFanoLatticeAffine (fun x => max
    (min (Q.centers.inf' Q.nonempty (fun z => Q.height z+(Q.slope:ℝ)*dist x z)) Q.hi) Q.lo)
  exact ((finsetMin Q.centers Q.nonempty _ (fun z _ =>
    nonneg_affine_post (h z) _ _ Q.slope.coe_nonneg)).inf (const Q.hi)).sup (const Q.lo)

private theorem poly_def {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : CurveOminimal) {signature : Language.Signature} (M : Language.Interprets signature L.code)
    {C : Set X} (h : ClosedPolyhedron C) : L.code.Rel C := by
  obtain ⟨n,a,b,rfl⟩ := h
  rw [show {x | ∀ i, a i x ≤ b i} = ⋂ i, {x | a i x ≤ b i} from by ext x; simp]
  apply L.code.all
  intro i
  have h := M.neg (M.pull (L.code.pair (M.const (X := X) (b i)) (L.linear (a i))) M.lt)
  convert h using 1
  ext x
  simp [not_lt]

/-- Finite polyhedral-affine maps are definable using the ordered field
    operations and real parameters. -/
theorem PiecewiseAffine.map {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (L : CurveOminimal)
    {signature : Language.Signature} (M : Language.Interprets signature L.code)
    {f : X → ℝ} (h : PiecewiseAffine f) : L.code.Map f := by
  obtain ⟨n,C,a,b,hC,h⟩ := h
  let A (i : Fin n) := {z : X × ℝ | z.1 ∈ C i} ∩ {z | a i z.1+b i = z.2}
  have hA (i : Fin n) : L.code.Rel (A i) := by
    have ha : L.code.Map (fun x : X => a i x+b i) :=
      L.code.comp (g := fun p : ℝ × ℝ => p.1+p.2) (L.code.pair (L.linear (a i)) (M.const (b i))) M.add
    exact M.conj (M.pull L.code.fst (poly_def L M (h i).1))
      (L.code.equal (L.code.comp (g := fun x : X => a i x+b i) L.code.fst ha) L.code.snd)
  apply M.graph
  have he : {z : X × ℝ | f z.1 = z.2} = (⋂ i, (A i)ᶜ)ᶜ := by
    classical
    ext z
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iInter,not_forall,not_not]
    constructor
    · intro hz
      have hx : z.1 ∈ ⋃ i, C i := hC.symm ▸ mem_univ z.1
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨i,hi,((h i).2 hi).symm.trans hz⟩
    · rintro ⟨i,hi,hz⟩
      exact ((h i).2 hi).trans hz
  rw [he]
  exact M.neg (L.code.all _ (fun i => M.neg (hA i)))

end ApplicationFanoLatticeAffine

variable {s d b : ℕ} {S : SideInfo s}

private def applicationFanoCoord {n : ℕ} (k : Fin n) : Block n →ₗ[ℝ] ℝ := LinearMap.proj k

/-- One class of actual encoder and decoder maps on the authorized ports. -/
def ApplicationFanoAffineCode (f : IndexCode S d b ℝ ℝ) : Prop :=
  (∀ k, Continuous (fun x => f.send x k) ∧
    ApplicationFanoLatticeAffine.PiecewiseAffine (fun x => f.send x k)) ∧
  (∀ i k, Continuous (fun z => f.decode i z k) ∧
    ApplicationFanoLatticeAffine.PiecewiseAffine (fun z => f.decode i z k))

theorem application_fano_cone_is_affine (f : IndexCode S d b ℝ ℝ) (hf : FormatConeIndexCode f) :
    ApplicationFanoAffineCode f := by
  constructor
  · intro k
    suffices h : ApplicationFanoLatticeAffine (fun x => f.send x k) from
      ⟨h.continuous,h.piecewiseAffine⟩
    obtain ⟨Q,hQ⟩ := hf.1 k
    rw [funext hQ]
    apply ApplicationFanoLatticeAffine.cone
    intro y
    apply ApplicationFanoLatticeAffine.piDist (fun x => x) y
    intro i
    apply ApplicationFanoLatticeAffine.piDist (fun x : Fin s → Block d => x i) (y i)
    intro j
    let read : (Fin s → Block d) →ₗ[ℝ] Block d := LinearMap.proj i
    exact ApplicationFanoLatticeAffine.realDist ((applicationFanoCoord j).comp read) (y i j)
  · intro i k
    suffices h : ApplicationFanoLatticeAffine (fun z => f.decode i z k) from
      ⟨h.continuous,h.piecewiseAffine⟩
    obtain ⟨Q,hQ⟩ := hf.2 i k
    rw [funext hQ]
    apply ApplicationFanoLatticeAffine.cone
    intro y
    simp only [Prod.dist_eq]
    apply ApplicationFanoLatticeAffine.sup
    · apply ApplicationFanoLatticeAffine.piDist Prod.fst y.1
      intro j
      let read : FormatCentralPorts S (fun _ => d) b i →ₗ[ℝ] Block b := LinearMap.fst ℝ _ _
      exact ApplicationFanoLatticeAffine.realDist ((applicationFanoCoord j).comp read) (y.1 j)
    · apply ApplicationFanoLatticeAffine.piDist Prod.snd y.2
      intro j
      apply ApplicationFanoLatticeAffine.piDist (fun x : FormatCentralPorts S (fun _ => d) b i => x.2 j) (y.2 j)
      intro l
      let read : FormatCentralPorts S (fun _ => d) b i →ₗ[ℝ] ((j : S i) → Block d) :=
        LinearMap.snd ℝ _ _
      let group : ((j : S i) → Block d) →ₗ[ℝ] Block d := LinearMap.proj j
      exact ApplicationFanoLatticeAffine.realDist ((applicationFanoCoord l).comp (group.comp read)) (y.2 j l)

theorem application_fano_affine_decode_map (L : CurveOminimal)
    {signature : Language.Signature} (M : Language.Interprets signature L.code)
    (f : IndexCode S d b ℝ ℝ) (hf : ApplicationFanoAffineCode f) (i : Fin s) :
    L.code.Map (f.decode i) :=
  L.code.tuple (fun k => ApplicationFanoLatticeAffine.PiecewiseAffine.map L M (hf.2 i k).2)

#print axioms Network.application_fano_cone_is_affine
#print axioms Network.application_fano_affine_decode_map

end Network
