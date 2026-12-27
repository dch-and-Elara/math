import Width.ActiveBlock
import Width.LocalReturn
import ThetaGauge.Gauge
import Mathlib.Topology.Order.Lattice

open scoped Matrix BigOperators

namespace Width

section BlockLift

variable {K : Type*} {J : K → Type*} [DecidableEq K]

/-- Extension by zero into a specified summand. -/
def putBlock {R : Type*} [Zero R] (g : K) (x : J g → R) (i : Sigma J) : R :=
  if h : i.1 = g then x (h ▸ i.2) else 0

def getBlock {R : Type*} (g : K) (x : Sigma J → R) : J g → R :=
  fun i => x ⟨g,i⟩

/-- Single block from the source guard summand to the target guard summand. -/
def liftBlock {R : Type*} [Zero R] {g h : K} (M : Matrix (J h) (J g) R) :
    Matrix (Sigma J) (Sigma J) R := fun i j =>
  if hi : i.1 = h then
    if hj : j.1 = g then M (hi ▸ i.2) (hj ▸ j.2) else 0
  else 0

theorem getBlock_putBlock_same {R : Type*} [Zero R] (g : K) (x : J g → R) :
    getBlock g (putBlock g x) = x := by funext i; simp [getBlock, putBlock]

theorem getBlock_putBlock_other {R : Type*} [Zero R] {g h : K} (hh : h ≠ g) (x : J g → R) :
    getBlock h (putBlock g x) = 0 := by funext i; simp [getBlock, putBlock, hh]

theorem liftBlock_mulVec {R : Type*} [Semiring R] [Fintype K] [∀ k, Fintype (J k)]
    {g h : K} (M : Matrix (J h) (J g) R) (x : Sigma J → R) :
    liftBlock M *ᵥ x = putBlock h (M *ᵥ getBlock g x) := by
  classical
  funext ⟨k,i⟩
  by_cases hk : k = h
  · subst k
    simp only [Matrix.mulVec, dotProduct, putBlock, dite_eq_left rfl, getBlock]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single g]
    · simp [liftBlock]
    · intro t _ ht
      simp [liftBlock, ht]
    · simp
  · simp [Matrix.mulVec, dotProduct, putBlock, liftBlock, hk]

theorem liftBlock_map {R S : Type*} [Semiring R] [Semiring S] (cast : R →+* S)
    {g h : K} (M : Matrix (J h) (J g) R) :
    (liftBlock M).map cast = liftBlock (M.map cast) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases ha : a = h <;> by_cases hb : b = g <;> simp [liftBlock,ha,hb]

variable [Fintype K] [Nonempty K] [∀ k, Fintype (J k)]

noncomputable def maxGauge (N : ∀ k, (J k → ℝ) → ℝ) (x : Sigma J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => N k (getBlock k x))

theorem maxGauge_le_iff (N : ∀ k, (J k → ℝ) → ℝ) (x : Sigma J → ℝ) (v : ℝ) :
    maxGauge N x ≤ v ↔ ∀ k, N k (getBlock k x) ≤ v := by
  simp [maxGauge, Finset.sup'_le_iff]

theorem le_maxGauge (N : ∀ k, (J k → ℝ) → ℝ) (x : Sigma J → ℝ) (k : K) :
    N k (getBlock k x) ≤ maxGauge N x := (maxGauge_le_iff N x (maxGauge N x)).mp le_rfl k

theorem maxGauge_putBlock (N : ∀ k, (J k → ℝ) → ℝ) (hN : ∀ k, N k 0 = 0)
    (g : K) (x : J g → ℝ) (hx : 0 ≤ N g x) : maxGauge N (putBlock g x) = N g x := by
  apply le_antisymm ((maxGauge_le_iff N _ _).mpr ?_)
  · simpa only [getBlock_putBlock_same] using le_maxGauge N (putBlock g x) g
  · intro k
    by_cases hk : k = g
    · subst k
      simp [getBlock_putBlock_same]
    · rw [getBlock_putBlock_other hk, hN]
      exact hx

noncomputable def liftedGauge (Q : ∀ k, J k → J k → Prop)
    (hq : ∀ k i j, Q k i j → i ≠ j) : ConeGauge (Sigma J) where
  V := maxGauge (fun k => ThetaGauge.W (Q k))
  pos x _ hx := by
    obtain ⟨⟨k,i⟩,hi⟩ : ∃ i : Sigma J, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    have hne : getBlock k x ≠ 0 := fun he => hi (congrFun he i)
    exact ((ThetaGauge.W_pos_iff (Q k) (hq k) _).mpr hne).trans_le (le_maxGauge _ x k)
  mono x y hx hxy := (maxGauge_le_iff _ _ _).mpr (fun k =>
    (ThetaGauge.W_mono (Q k) (hq k) (fun i => hx ⟨k,i⟩) (fun i => hxy ⟨k,i⟩)).trans
      (le_maxGauge _ y k))
  hom c x hc _ := by
    let N : ∀ k, (J k → ℝ) → ℝ := fun k => ThetaGauge.W (Q k)
    change maxGauge N (c • x) = c * maxGauge N x
    have heq k : N k (getBlock k (c • x)) = c * N k (getBlock k x) :=
      ThetaGauge.W_smul_nonneg (Q k) (hq k) hc _
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      (fun j => N j (getBlock j x))
    apply le_antisymm ((maxGauge_le_iff N _ _).mpr ?_)
    · rw [show maxGauge N x = N k (getBlock k x) from hk, ← heq k]
      exact le_maxGauge _ _ k
    · intro j
      rw [heq j]
      exact mul_le_mul_of_nonneg_left (le_maxGauge _ _ j) hc
  continuous := by
    have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty
        (fun k x => ThetaGauge.W (Q k) (getBlock k x))) :=
      Continuous.finset_sup' _ (fun k _ => (ThetaGauge.W_continuous (Q k) (hq k)).comp
        (continuous_pi fun i => continuous_apply (⟨k,i⟩ : Sigma J)))
    convert hc using 1
    funext x
    exact (Finset.sup'_apply (s := (Finset.univ : Finset K)) Finset.univ_nonempty
      (fun k (x : Sigma J → ℝ) => ThetaGauge.W (Q k) (getBlock k x)) x).symm

theorem liftedGauge_contract (Q : ∀ k, J k → J k → Prop)
    (hq : ∀ k i j, Q k i j → i ≠ j) {g h : K} {c : ℝ} (hc : 0 ≤ c)
    (M : Matrix (J h) (J g) ℝ)
    (_hM : ∀ i j, 0 ≤ M i j)
    (hcontra : ∀ x : J g → ℝ, (∀ j, 0 ≤ x j) →
      ThetaGauge.W (Q h) (M *ᵥ x) ≤ c * ThetaGauge.W (Q g) x)
    (x : Sigma J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (liftedGauge Q hq).V (liftBlock M *ᵥ x) ≤ c * (liftedGauge Q hq).V x := by
  rw [liftBlock_mulVec]
  change maxGauge _ (putBlock h (M *ᵥ getBlock g x)) ≤ c * maxGauge _ x
  rw [maxGauge_putBlock _ (fun k => ThetaGauge.W_zero (Q k) (hq k)) _ _
    (ThetaGauge.W_nonneg (Q h) (hq h) _)]
  exact (hcontra _ (fun j => hx ⟨g,j⟩)).trans (mul_le_mul_of_nonneg_left (le_maxGauge _ x g) hc)

end BlockLift

end Width




