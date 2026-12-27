import Width.Ratio
import Width.Return
import Mathlib.Tactic.FieldSimp

open scoped Matrix BigOperators Function

namespace Width

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Product in forward time, with the latest matrix on the left. -/
def matrixWord {R : Type*} [Semiring R] (A : ℕ → Matrix I I R) : ℕ → Matrix I I R
  | 0 => 1
  | n+1 => A n * matrixWord A n

theorem matrixWord_add {R : Type*} [Semiring R] (A : ℕ → Matrix I I R) (i n : ℕ) :
    matrixWord A (i+n) = matrixWord (fun j => A (i+j)) n * matrixWord A i := by
  induction n with
  | zero => simp [matrixWord]
  | succ n ih =>
    change A (i+n) * matrixWord A (i+n) = (A (i+n) * matrixWord (fun j => A (i+j)) n) * matrixWord A i
    rw [ih, mul_assoc]

theorem matrixWord_nonneg (A : ℕ → Matrix I I ℝ) (hA : ∀ n i j, 0 ≤ A n i j) :
    ∀ n i j, 0 ≤ matrixWord A n i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [matrixWord, Matrix.one_apply,h]
  | succ n ih =>
    intro i j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA n i k) (ih k j))

theorem matrixWord_state (A : ℕ → Matrix I I ℝ) (y : ℕ → I → ℝ)
    (hy : ∀ n, A n *ᵥ y n = y (n+1)) (i n : ℕ) :
    matrixWord (fun j => A (i+j)) n *ᵥ y i = y (i+n) := by
  induction n with
  | zero => simp [matrixWord]
  | succ n ih =>
    rw [Nat.add_succ, matrixWord, ← Matrix.mulVec_mulVec, ih, hy]
    congr 1

omit [DecidableEq I] in theorem common_column_interval {B : Matrix I I ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {x y : I → ℝ} {a b c : ℝ} (h : InRatioInterval x y a b)
    (hc₀ : 0 ≤ c) (_hc₁ : c ≤ 1) (j : I) (hy : 0 < y j)
    (hc : ∀ i, c * (B *ᵥ y) i ≤ B i j * y j) :
    ∃ a' b', a ≤ a' ∧ b' ≤ b ∧ b'-a' = (1-c)*(b-a) ∧
      InRatioInterval (B *ᵥ x) (B *ᵥ y) a' b' := by
  let r := x j / y j
  have hrl : a ≤ r := (le_div_iff₀ hy).mpr (h j).1
  have hru : r ≤ b := (div_le_iff₀ hy).mpr (h j).2
  have he : x j = r * y j := ((div_mul_cancel₀ (x j) hy.ne').symm)
  refine ⟨c*r+(1-c)*a,c*r+(1-c)*b,?_,?_,
    common_column_interval_width a b c r,mulVec_common_column hB h j he hrl hru hc⟩
  · nlinarith [mul_le_mul_of_nonneg_left hrl hc₀]
  · nlinarith [mul_le_mul_of_nonneg_left hru hc₀]

/-- Arbitrarily many interleaved nonnegative steps are harmless: each
    complete distinguished block reduces the interval width by 1-c. -/
theorem ratio_after_disjoint_returns {Ω : Type*} {T : Ω → Ω} {D : Set Ω} {z : Ω}
    (A : ℕ → Matrix I I ℝ) (hA : ∀ n i j, 0 ≤ A n i j)
    (y : ℕ → I → ℝ) (hy : ∀ n, A n *ᵥ y n = y (n+1))
    (ell : ℕ) (col : I) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hreturn : ∀ j, T^[j] z ∈ D → 0 < y j col ∧
      ∀ i, c * y (j+ell) i ≤ matrixWord (fun k => A (j+k)) ell i col * y j col)
    (x : I → ℝ) (a b : ℝ) (hab : InRatioInterval x (y 0) a b)
    (m n : ℕ) (hocc : hasDisjointOccurrences T D ell z m n) :
    ∃ a' b', a ≤ a' ∧ b' ≤ b ∧ b'-a' = (1-c)^m*(b-a) ∧
      InRatioInterval (matrixWord A n *ᵥ x) (y n) a' b' := by
  have preserve (u v : ℕ) (huv : u ≤ v) (lo hi : ℝ)
      (h : InRatioInterval (matrixWord A u *ᵥ x) (y u) lo hi) :
      InRatioInterval (matrixWord A v *ᵥ x) (y v) lo hi := by
    have he : u + (v-u) = v := Nat.add_sub_of_le huv
    have h' := mulVec_ratio_interval
      (matrixWord_nonneg (fun j => A (u+j)) (fun j => hA (u+j)) (v-u)) h
    rw [Matrix.mulVec_mulVec, ← matrixWord_add, matrixWord_state A y hy, he] at h'
    exact h'
  induction m generalizing n with
  | zero =>
    refine ⟨a,b,le_rfl,le_rfl,by simp, preserve 0 n (Nat.zero_le _) a b ?_⟩
    simpa [matrixWord] using hab
  | succ m ih =>
    obtain ⟨j,hjn,hD,hprev⟩ := hocc
    obtain ⟨a₁,b₁,ha₁,hb₁,hw₁,hr₁⟩ := ih j hprev
    have hJ := hreturn j hD
    have hstate := matrixWord_state A y hy j ell
    obtain ⟨a₂,b₂,ha₂,hb₂,hw₂,hr₂⟩ :=
      common_column_interval (matrixWord_nonneg (fun k => A (j+k)) (fun k => hA (j+k)) ell)
        hr₁ hc₀ hc₁ col hJ.1 (by simpa only [hstate] using hJ.2)
    rw [Matrix.mulVec_mulVec, ← matrixWord_add, hstate] at hr₂
    exact ⟨a₂,b₂,ha₁.trans ha₂,hb₂.trans hb₁,by rw [hw₂,hw₁,pow_succ']; ring,
      preserve (j+ell) n hjn a₂ b₂ hr₂⟩

/-- Uniform row shares from a finite support, a fixed positive column and
    bounds on the initial column mass and the final coordinates. -/
theorem positive_column_share (Q : Matrix I I ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (support : Finset I) (j : I) (a M : ℝ) (ha : 0 < a) (hM : 0 < M)
    (hcol : ∀ i ∈ support, 0 < Q i j) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ y : I → ℝ, a ≤ y j → (∀ i ∈ support, (Q *ᵥ y) i ≤ M) →
      (∀ i ∉ support, (Q *ᵥ y) i = 0) →
      ∀ i, c * (Q *ᵥ y) i ≤ Q i j * y j := by
  classical
  let f : I → ℝ := fun i => Q i j * a / M
  let d := insert (1 : ℝ) (support.image f)
  have hd : d.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hp : ∀ r ∈ d, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · norm_num
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr'
      exact div_pos (mul_pos (hcol i hi) ha) hM
  have hmin : 0 < d.min' hd := hp _ (Finset.min'_mem _ _)
  have hone : d.min' hd ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  let c := (d.min' hd)/2
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨c,hc,by dsimp [c]; linarith,?_⟩
  intro y hy hup hz i
  by_cases hi : i ∈ support
  · have hs : c ≤ f i := by
      have h := Finset.min'_le d (f i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi))
      dsimp [c]
      linarith
    calc
      c * (Q *ᵥ y) i ≤ c*M := mul_le_mul_of_nonneg_left (hup i hi) hc.le
      _ ≤ Q i j * a := (le_div_iff₀ hM).mp hs
      _ ≤ Q i j * y j := mul_le_mul_of_nonneg_left hy (hQ i j)
  · rw [hz i hi, mul_zero]
    exact mul_nonneg (hQ i j) (ha.le.trans hy)

end Width

