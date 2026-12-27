import Ising.Finite

namespace Ising

open Finset
open scoped BigOperators

abbrev Config (V : Type*) := V → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]
@[simp] lemma spin_sq (b : Bool) : spin b ^ 2 = 1 := by cases b <;> norm_num [spin]

section
variable {V : Type*} [Fintype V] [DecidableEq V]

def Agrees (B : Finset V) (s t : Config V) : Prop := ∀ i ∈ B, s i = t i

instance (B : Finset V) (s t : Config V) : Decidable (Agrees B s t) :=
  inferInstanceAs (Decidable (∀ i ∈ B, s i = t i))

abbrev State (B : Finset V) (η : Config V) := {s : Config V // Agrees B s η}

instance (B : Finset V) (η : Config V) : Nonempty (State B η) := ⟨⟨η, fun _ _ ↦ rfl⟩⟩

/-- Couplings are written on ordered pairs, with energy factor 1/2, so an edge is
counted once. The diagonal can be zero since it adds only a constant. -/
structure Interaction (V : Type*) where
  J : V → V → ℝ
  symm : ∀ i j, J i j = J j i
  nonneg : ∀ i j, 0 ≤ J i j
  diagonal : ∀ i, J i i = 0

noncomputable def energy (J : Interaction V) (g : V → ℝ) (s : Config V) : ℝ :=
  (∑ i, ∑ j, J.J i j * spin (s i) * spin (s j)) / 2 + ∑ i, g i * spin (s i)

noncomputable def weight (J : Interaction V) (g : V → ℝ) (s : Config V) : ℝ :=
  Real.exp (energy J g s)

noncomputable def gibbs (J : Interaction V) (g : V → ℝ)
    (B : Finset V) (η : Config V) : Law (State B η) :=
  Law.normalize (fun s ↦ weight J g s.val) (fun _ ↦ (Real.exp_pos _).le)
    (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty)

lemma gibbs_pos (J : Interaction V) (g : V → ℝ)
    (B : Finset V) (η : Config V) (s : State B η) :
    0 < (gibbs J g B η).mass s :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty)

noncomputable def pinnedMean (J : Interaction V) (g : V → ℝ)
    (B : Finset V) (η : Config V) (f : Config V → ℝ) : ℝ :=
  (gibbs J g B η).mean (fun s ↦ f s.val)

def observe {B : Finset V} {η : Config V} (U : Finset V) (s : State B η) :
    U → Bool := fun i ↦ s.val i

lemma observe_eq_iff {B : Finset V} {η : Config V} (U : Finset V) (s t : State B η) :
    observe U s = observe U t ↔ Agrees U s.val t.val := by
  exact ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i i.property⟩

lemma agrees_union {B U : Finset V} {s t : Config V} :
    Agrees (B ∪ U) s t ↔ Agrees B s t ∧ Agrees U s t := by
  simp only [Agrees, mem_union]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
    fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩

/-- The observation fiber on a previously pinned cube is the cube with the union
of the old and new pins. -/
def fiberEquiv {B : Finset V} {η : Config V} (U : Finset V) (s : State B η) :
    {t : State B η // observe U t = observe U s} ≃ State (B ∪ U) s.val where
  toFun t := ⟨t.val.val, agrees_union.mpr ⟨fun i hi ↦
    (t.val.property i hi).trans (s.property i hi).symm, (observe_eq_iff U _ _).mp t.property⟩⟩
  invFun t := ⟨⟨t.val, fun i hi ↦ ((agrees_union.mp t.property).1 i hi).trans
    (s.property i hi)⟩, (observe_eq_iff U _ _).mpr (agrees_union.mp t.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma pinnedMean_eq_ratio (J : Interaction V) (g : V → ℝ)
    (B : Finset V) (η : Config V) (f : Config V → ℝ) :
    pinnedMean J g B η f =
      (∑ s : State B η, weight J g s.val * f s.val) / ∑ s : State B η, weight J g s.val := by
  simp only [pinnedMean, Law.mean, gibbs, Law.normalize, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro s _
  ring

theorem project_gibbs (J : Interaction V) (g : V → ℝ)
    {B : Finset V} {η : Config V} (U : Finset V) (s : State B η)
    (f : Config V → ℝ) :
    (gibbs J g B η).project (observe U) (fun t ↦ f t.val) s =
      pinnedMean J g (B ∪ U) s.val f := by
  classical
  rw [pinnedMean_eq_ratio]
  unfold Law.project Law.fiberMass
  have transfer (h : Config V → ℝ) :
      (∑ t : State B η, if observe U t = observe U s then h t.val else 0) =
        ∑ t : State (B ∪ U) s.val, h t.val := by
    rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
    exact Fintype.sum_equiv (fiberEquiv U s)
      (fun t : {t : State B η // observe U t = observe U s} ↦ h t.val.val)
      (fun t : State (B ∪ U) s.val ↦ h t.val) (fun _ ↦ rfl)
  let Z := ∑ t : State B η, weight J g t.val
  have hZ : 0 < Z := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  simp only [gibbs, Law.normalize]
  change (∑ t : State B η, if observe U t = observe U s then
      weight J g t.val / Z * f t.val else 0) /
    (∑ t : State B η, if observe U t = observe U s then weight J g t.val / Z else 0) = _
  have hn : (∑ t : State B η, if observe U t = observe U s then
      weight J g t.val / Z * f t.val else 0) =
      (∑ t : State (B ∪ U) s.val, weight J g t.val * f t.val) / Z := by
    rw [← transfer (fun t ↦ weight J g t * f t)]
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases ht : observe U t = observe U s <;> simp [ht, div_eq_mul_inv] <;> ring
  have hd : (∑ t : State B η, if observe U t = observe U s then
      weight J g t.val / Z else 0) =
      (∑ t : State (B ∪ U) s.val, weight J g t.val) / Z := by
    rw [← transfer (weight J g), div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases ht : observe U t = observe U s <;> simp [ht, div_eq_mul_inv]
  rw [hn, hd]
  field_simp [hZ.ne']

/-- Equal pin assignments on the pinned set induce the same law. -/
lemma pinnedMean_congr (J : Interaction V) (g : V → ℝ) (B : Finset V)
    {s t : Config V} (h : Agrees B s t) (f : Config V → ℝ) :
    pinnedMean J g B s f = pinnedMean J g B t f := by
  simp only [pinnedMean_eq_ratio]
  let e : State B s ≃ State B t :=
    { toFun := fun u ↦ ⟨u.val, fun i hi ↦ (u.property i hi).trans (h i hi)⟩
      invFun := fun u ↦ ⟨u.val, fun i hi ↦ (u.property i hi).trans (h i hi).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun u ↦ weight J g u.val * f u.val)
    (fun u ↦ weight J g u.val * f u.val) (fun _ ↦ rfl)]
  rw [Fintype.sum_equiv e (fun u ↦ weight J g u.val)
    (fun u ↦ weight J g u.val) (fun _ ↦ rfl)]

noncomputable def corr (J : Interaction V) (x y : V) : ℝ :=
  pinnedMean J 0 ∅ (fun _ ↦ false) (fun s ↦ spin (s x) * spin (s y))

lemma corr_symm (J : Interaction V) (x y : V) : corr J x y = corr J y x := by
  simp only [corr, mul_comm]

end
end Ising
