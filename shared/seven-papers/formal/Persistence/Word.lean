import Persistence.Face

open Matrix Filter Set MeasureTheory Width
open scoped Topology BigOperators Classical ENNReal Function
namespace Persistence
noncomputable section

variable {L X I : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    [TopologicalSpace L] [DiscreteTopology L]
    [MeasurableSpace (Path L X)] [BorelSpace (Path L X)]
variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}

def letters (p : Path L X) (n : ℕ) := (p n).1

def cylinder (v : X → I → ℝ) (S : Finset I) (n : ℕ) (w : Fin n → L) : Set (Path L X) :=
  hit v S ∩ ((shiftPath (n:ℤ)) ⁻¹' hit v S) ∩ {p | ∀ j : Fin n, letters p j.val = w j}

lemma cylinder_measurable (hv : Continuous v) (S : Finset I) (n : ℕ) (w : Fin n → L) :
    MeasurableSet (cylinder (X:=X) v S n w) := by
  refine ((measurable_hit hv S).inter ((measurable_hit hv S).preimage
    (continuous_shiftPath _).measurable)).inter ?_
  rw [show {p : Path L X | ∀ j : Fin n, letters p j.val = w j} =
        ⋂ j, {p : Path L X | letters p j.val = w j} by ext; simp]
  apply MeasurableSet.iInter
  intro j
  exact ((isOpen_discrete ({w j} : Set L)).preimage
    (continuous_fst.comp (continuous_apply (j.val:ℤ)))).measurableSet

def Strong (B : L → Matrix I I ℝ) (v : X → I → ℝ) (S : Finset I)
    (μ : ProbabilityMeasure (Path L X)) : Prop :=
  ∃ (n : ℕ) (w : Fin n → L) (j : I), 0 < n ∧ j ∈ S ∧
    μ.toMeasure (cylinder v S n w) ≠ 0 ∧
    ∀ p ∈ cylinder v S n w, ∀ i ∈ S, 0 < forward B (letters p) n i j

def Weak (B : L → Matrix I I ℝ) (v : X → I → ℝ) (S : Finset I) (p : Path L X) : Prop :=
  ∀ (n : ℕ) (j : I), 0 < n → j ∈ S → shiftPath (n:ℤ) p ∈ hit v S →
    ¬ ∀ i ∈ S, 0 < forward B (letters p) n i j

omit [TopologicalSpace L] [DiscreteTopology L] in
lemma same_prefix {a b : ℕ → L} (n : ℕ) (h : ∀ t < n, a t = b t) :
    forward B a n = forward B b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward,forward,h n (by omega),ih (fun t ht => h t (by omega))]

omit [TopologicalSpace X] [BorelSpace (Path L X)] in
lemma weak_ae [Countable L] {S : Finset I} {μ : ProbabilityMeasure (Path L X)}
    (h : ¬ Strong B v S μ) : ∀ᵐ p ∂μ.toMeasure, p ∈ hit v S → Weak B v S p := by
  have all : ∀ᵐ p ∂μ.toMeasure, ∀ (n : ℕ) (w : Fin n → L),
      p ∈ cylinder v S n w → μ.toMeasure (cylinder v S n w) ≠ 0 := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro w
    by_cases e : μ.toMeasure (cylinder v S n w) = 0
    · have out : ∀ᵐ p ∂μ.toMeasure, p ∉ cylinder v S n w := by simpa [ae_iff] using e
      exact out.mono fun p hp h' => (hp h').elim
    exact Eventually.of_forall fun _ _ => e
  filter_upwards [all] with p hp hs n j hn hj hr hw
  let w (i : Fin n) := letters p i.val
  exact h ⟨n,w,j,hn,hj,hp n w ⟨⟨hs,hr⟩,fun _ => rfl⟩,fun q hq i hi => by
    rw [same_prefix (a:=letters q) (b:=letters p) n (fun t ht => hq.2 ⟨t,ht⟩)]
    exact hw i hi⟩

lemma shift_iterate (n : ℕ) (p : Path L X) :
    (shiftPath (1:ℤ))^[n] p = shiftPath (n:ℤ) p := by
  induction n with
  | zero => funext t; simp [shiftPath]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext t
    simp [shiftPath,add_assoc,add_comm (1 : ℤ)]

lemma returns (hv : Continuous v) {S : Finset I} {μ : ProbabilityMeasure (Path L X)}
    (h : law B v μ) :
    ∀ᵐ p ∂μ.toMeasure, p ∈ hit v S → ∃ n : ℕ, 0 < n ∧ shiftPath (n:ℤ) p ∈ hit v S := by
  filter_upwards [(h.1 1).conservative.ae_mem_imp_frequently_image_mem
    (measurable_hit hv S).nullMeasurableSet] with p hp hs
  obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp (hp hs) 1
  exact ⟨n,hn,by rwa [shift_iterate] at hn'⟩

end
end Persistence
