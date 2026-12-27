import Network.AlignBinomial
import Network.Fano
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Network.Align
open Filter MeasureTheory ProbabilityTheory Finset
open scoped _root_.Topology
abbrev Vec (I : Type) := I → ℝ
abbrev Mat (I B : Type) := Vec I →ₗ[ℝ] Vec B
def size (I : Type) [Fintype I] : ℝ := Fintype.card I
@[simp] theorem size_nonneg (I : Type) [Fintype I] : 0 ≤ size I := by unfold size; positivity

variable {I B : Type} [Fintype I] [Fintype B]
def sq (x : Vec I) : ℝ := ∑ i, (x i)^2
theorem sq_nn (x : Vec I) : 0 ≤ sq x := sum_nonneg (fun _ _ => sq_nonneg _)

def γ (I : Type) [Fintype I] : Measure (Vec I) := Measure.pi fun _ => gaussianReal 0 1
instance (I : Type) [Fintype I] : IsProbabilityMeasure (γ I) := by unfold γ; infer_instance
def avg (f : Vec I → ℝ) := ∫ x, f x ∂γ I
theorem avg_nn {f : Vec I → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := integral_nonneg h
def hs (J : Mat I B) := avg fun z => sq (J z)
theorem hs_nn (J : Mat I B) : 0 ≤ hs J := avg_nn fun _ => sq_nn _
def Bound (J : Mat I B) (c : ℝ) := ∀ z, sq (J z) ≤ c ^ 2 * sq z
def Orth (P : Mat I I) : Prop :=
  (∀ x, P (P x) = P x) ∧ ∀ x y, ∑ i, P x i * y i = ∑ i, x i * P y i

def φ (u : ℝ) : ℝ := cdf (gaussianReal 0 1) u
def uniform (I : Type) [Fintype I] : Measure (Vec I) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)
def base (t : ℝ) (x : Vec I) : Vec I := fun i => Real.sqrt (1-t^2) * x i
def rot (t : ℝ) (x z : Vec I) : Vec I := fun i => base t x i + t * z i
def raw (t : ℝ) (x z : Vec I) : Vec I := φ ∘ rot t x z
def mean (f : Vec I → Vec B) (t : ℝ) (x : Vec I) : Vec B :=
  fun j => avg fun z => f (rot t x z) j
def first (f : Vec I → Vec B) (t : ℝ) (x : Vec I) : Mat I B where
  toFun y j := ∑ i, (avg (fun z => f (rot t x z) j * z i) / t) * y i
  map_add' y w := by ext; simp [mul_add, sum_add_distrib]
  map_smul' a y := by ext; simp [Finset.mul_sum, mul_left_comm]
def residual (f : Vec I → Vec B) (t : ℝ) (x z : Vec I) :=
  sq (fun j => (f (rot t x z) j - mean f t x j) / t - first f t x z j)
def remAvg (f : Vec I → Vec B) (t : ℝ) (x : Vec I) :=
  avg (residual f t x)
def variance (f : Vec I → Vec B) (t : ℝ) (x : Vec I) :=
  avg (fun z => sq (fun j => (f (rot t x z) j - mean f t x j)/t))
def Lip (f : Vec I → Vec B) (K : ℝ) :=
  ∀ x y : Vec I, ∀ r : ℝ, 0 ≤ r → (∀ i, |x i - y i| ≤ r) → ∀ j, |f x j - f y j| ≤ K*r

/-- Standard Gaussian statements used below. No networks, scales chosen from
    data, source widths or information inequalities occur in these facts. -/
structure Chaos : Prop where
  contraction : ∀ x y, |φ x - φ y| ≤ |x-y|
  cont : Continuous φ
  quantile : ∀ A : ℝ, 0 < A → ∃ L : ℝ, 0 < L ∧ ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ x y, |g x - g y| ≤ L * |x-y|) ∧ ∀ x, g (φ x) = max (-A) (min A x)
  transform : ∀ {I : Type} [Fintype I] (t : ℝ), 0 < t → t ≤ 1 →
    ∀ h : Vec I → ℝ, Continuous h →
    (∀ x, Integrable (fun z => h (raw t x z)) (γ I)) ∧
    Integrable (fun x => avg fun z => h (raw t x z)) (γ I) ∧
    avg (fun x => avg fun z => h (raw t x z)) = ∫ y, h y ∂uniform I
  scalar : ∀ {I : Type} [Fintype I] (i : I),
    Integrable (fun z : Vec I => z i ^ 2) (γ I) ∧ avg (fun z : Vec I => z i ^ 2) = 1 ∧
    Integrable (fun z : Vec I => z i ^ 4) (γ I) ∧ avg (fun z : Vec I => z i ^ 4) = 3
  linear : ∀ {I B : Type} [Fintype I] [Fintype B] (J : Mat I B),
    Integrable (fun z => sq (J z)) (γ I)
  projection : ∀ {I B : Type} [Fintype I] [Fintype B] (f : Vec I → Vec B) K,
    0 ≤ K → Lip f K → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x,
    variance f t x ≤ size B * K^2 ∧ remAvg f t x + hs (first f t x) = variance f t x ∧
    Integrable (residual f t x) (γ I)
  /-- Parseval for the bidegrees (l-k,k) of a rotated Gaussian vector.
      The first sum omits the Z-constant part, the second retains only
      Z-linear terms. Neither sum is evaluated in this input. -/
  double : ∀ {I B : Type} [Fintype I] [Fintype B] (f : Vec I → Vec B) K,
    0 ≤ K → Lip f K → ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (variance f t) (γ I) ∧ Integrable (fun x => hs (first f t x)) (γ I) ∧
      HasSum (fun l => ∑ k ∈ range (l+1), if k = 0 then 0 else bidegree (t^2) (a l) l k)
        (t^2 * avg (variance f t)) ∧
      HasSum (fun l => ∑ k ∈ range (l+1), if k = 1 then bidegree (t^2) (a l) l k else 0)
        (t^2 * avg (fun x => hs (first f t x)))

theorem Chaos.hermite (G : Chaos) : ∀ {I B : Type} [Fintype I] [Fintype B] (f : Vec I → Vec B) K,
    0 ≤ K → Lip f K → ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (variance f t) (γ I) ∧ Integrable (fun x => hs (first f t x)) (γ I) ∧
      HasSum (fun l : ℕ => (1 - (1-t^2)^l) * a l / t^2) (avg (variance f t)) ∧
      HasSum (fun l : ℕ => (l*t^2*(1-t^2)^(l-1)) * a l / t^2)
        (avg (fun x => hs (first f t x))) := by
  intro I B _ _ f K hK hf
  obtain ⟨a,ha,h⟩ := G.double f K hK hf
  refine ⟨a,ha,fun t ht ht' => ?_⟩
  obtain ⟨hv,hj,sv,sj⟩ := h t ht ht'
  exact ⟨hv,hj,sum_rotation ht sv sj⟩

theorem Chaos.second (G : Chaos) (I : Type) [Fintype I] :
    Integrable sq (γ I) ∧ avg (sq (I := I)) = size I := by
  have hi := fun i (_ : i ∈ (univ : Finset I)) => (G.scalar i).1
  unfold avg sq size
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  have he (i : I) : (∫ z : Vec I, z i ^ 2 ∂γ I) = 1 := (G.scalar i).2.1
  simp [he]

theorem Chaos.moments (G : Chaos) (a : Vec I) :
    Integrable (fun z : Vec I => ∑ i, (a i ^ 2 * z i ^ 2 + z i ^ 4)) (γ I) ∧
    avg (fun z : Vec I => ∑ i, (a i ^ 2 * z i ^ 2 + z i ^ 4)) = sq a + 3 * size I := by
  have hi (i : I) (_ : i ∈ univ) : Integrable (fun z : Vec I =>
      a i ^ 2 * z i ^ 2 + z i ^ 4) (γ I) :=
    ((G.scalar i).1.const_mul _).add (G.scalar i).2.2.1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  have he (i : I) : (∫ z : Vec I, a i ^ 2 * z i ^ 2 + z i ^ 4 ∂γ I) = a i ^ 2 + 3 := by
    obtain ⟨h2,e2,h4,e4⟩ := G.scalar i
    unfold avg at e2 e4
    rw [integral_add (h2.const_mul _) h4,integral_const_mul,e2,e4,mul_one]
  unfold avg sq size
  rw [integral_finsetSum _ hi]
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (3:ℝ)]

theorem Chaos.poincare (G : Chaos) (f : Vec I → Vec B) (K : ℝ)
    (hK : 0 ≤ K) (hf : Lip f K) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (x : Vec I) :
    variance f t x ≤ size B * K^2 ∧ hs (first f t x) ≤ variance f t x ∧
    Integrable (residual f t x) (γ I) := by
  obtain ⟨h,e,i⟩ := G.projection _ _ hK hf t ht ht' x
  exact ⟨h,e ▸ le_add_of_nonneg_left (avg_nn fun _ => sq_nn _),i⟩

theorem Chaos.parseval (G : Chaos) : ∀ {I B : Type} [Fintype I] [Fintype B] (f : Vec I → Vec B) K,
    0 ≤ K → Lip f K → ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (variance f t) (γ I) ∧ Integrable (remAvg f t) (γ I) ∧
      HasSum (fun l : ℕ => (1 - (1-t^2)^l) * a l / t^2) (avg (variance f t)) ∧
      HasSum (fun l : ℕ => (1 - (1-t^2)^l - l*t^2*(1-t^2)^(l-1)) * a l / t^2)
        (avg (remAvg f t)) := by
  intro I B _ _ f K hK hf
  obtain ⟨a,ha,he⟩ := G.hermite f K hK hf
  refine ⟨a,ha,fun t ht ht' => ?_⟩
  obtain ⟨hv,hi,sv,si⟩ := he t ht ht'
  have h : remAvg f t = fun x => variance f t x - hs (first f t x) := by
    funext x
    exact eq_sub_of_add_eq (G.projection _ _ hK hf t ht ht' x).2.1
  rw [h]
  refine ⟨hv,hv.sub hi,sv,?_⟩
  have heq : avg (fun x => variance f t x - hs (first f t x)) =
      avg (variance f t) - avg (fun x => hs (first f t x)) := integral_sub hv hi
  rw [heq]
  exact (sv.sub si).congr_fun (fun i => by ring)

#print axioms Chaos.hermite
#print axioms Chaos.parseval
end Network.Align