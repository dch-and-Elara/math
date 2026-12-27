import Patches.Dimension
import Network.ZeroDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Network.Source
open Set Metric
open scoped _root_.Topology

/-- A finite nonempty similarity system on the line, including reflections. -/
structure LineIFS (m : ℕ) where
  scale : Fin (m+1) → ℝ
  shift : Fin (m+1) → ℝ
  nonzero : ∀ i, scale i ≠ 0
  contracts : ∀ i, |scale i| < 1

variable {m : ℕ} (F : LineIFS m)

def LineIFS.word (F : LineIFS m) : List (Fin (m+1)) → ℝ → ℝ
  | [], x => x
  | i::w, x => F.shift i + F.scale i * F.word w x

def LineIFS.slope (F : LineIFS m) (w : List (Fin (m+1))) : ℝ := (w.map F.scale).prod

theorem LineIFS.slope_nonzero (w : List (Fin (m+1))) : F.slope w ≠ 0 := by
  induction w with
  | nil => simp [LineIFS.slope]
  | cons i w ih => exact mul_ne_zero (F.nonzero i) ih

theorem LineIFS.word_affine (w : List (Fin (m+1))) (x : ℝ) :
    F.word w x = F.word w 0+F.slope w*x := by
  induction w with
  | nil => simp [LineIFS.word,LineIFS.slope]
  | cons i w ih =>
    simp only [LineIFS.word,List.map_cons,List.prod_cons,LineIFS.slope] at ih ⊢
    rw [ih]
    ring

noncomputable def LineIFS.relative (F : LineIFS m) (u v : List (Fin (m+1))) (x : ℝ) :=
  (F.word v x-F.word u 0)/F.slope u

theorem LineIFS.relative_inverse (u v : List (Fin (m+1))) (x : ℝ) :
    F.word u (F.relative u v x) = F.word v x := by
  rw [F.word_affine,LineIFS.relative,mul_div_cancel₀ _ (F.slope_nonzero u)]
  ring

def LineIFS.WeakSeparation (F : LineIFS m) : Prop :=
  id ∉ closure {f : ℝ → ℝ | ∃ u v : List (Fin (m+1)), u ≠ [] ∧ v ≠ [] ∧ u ≠ v ∧
    f = F.relative u v ∧ f ≠ id}

def LineIFS.Attractor (F : LineIFS m) (K : Set ℝ) : Prop :=
  IsCompact K ∧ (∃ x ∈ K, ∃ y ∈ K, x ≠ y) ∧
    K = ⋃ i : Fin (m+1), (fun x => F.shift i + F.scale i*x) '' K

/-- Fraser–Henderson–Olson–Robinson, Theorem 1.3. This interface states the
    dimension dichotomy for attractors, independently of the network. -/
def LineIFS.DimensionDichotomy : Prop := ∀ (m : ℕ) (F : LineIFS m) (K : Set ℝ), F.Attractor K →
  (F.WeakSeparation → assouadDim K = (dimH K).toReal) ∧
  (¬ F.WeakSeparation → assouadDim K = 1)

theorem self_similar_exact (H : LineIFS.DimensionDichotomy) {s n : ℕ} (G : Topology s n)
    {K : Set ℝ} (hK : F.Attractor K) (hs : F.WeakSeparation)
    (hp : 0 < (dimH K).toReal) (ht : (dimH K).toReal < 1) :
    ExactRegion G K = (scaleSource G (dimH K).toReal) ⁻¹' DiscreteRegion G := by
  have h := (H m F K hK).1 hs
  rw [← h] at hp ht ⊢
  exact assouad_subcritical_region G hK.1 hp ht

theorem self_similar_full (H : LineIFS.DimensionDichotomy) {s n : ℕ} (G : Topology s n)
    {K : Set ℝ} (hK : F.Attractor K) (hs : ¬F.WeakSeparation) :
    ExactRegion G K = LinearRegion G := by
  obtain ⟨x,hx,_,_,_⟩ := hK.2.1
  exact dimension_one_region G ⟨x,hx⟩ hK.1 ((H m F K hK).2 hs)

theorem self_similar_zero_budgets (H : LineIFS.DimensionDichotomy) {s n : ℕ} (G : Topology s n)
    {K : Set ℝ} (hK : F.Attractor K) (hs : F.WeakSeparation) (h0 : dimH K = 0)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Discrete G d b 2 2) (hf : ZeroError G f)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) (hε₁ : ε < 1) :
    ((normalized G d b N).1, fun w => ε*(normalized G d b N).2 w) ∈ ExactRegion G K := by
  have hz := (H m F K hK).1 hs
  rw [h0,ENNReal.toReal_zero] at hz
  exact zero_dimension_positive_budgets G hK.1 hz f hf hN hε hε₁

#print axioms Network.Source.self_similar_exact
#print axioms Network.Source.self_similar_full
end Network.Source
