import Width.Residual
import Mathlib.LinearAlgebra.Matrix.Rank

open Set Function
open scoped BigOperators

namespace Width

variable {K P Q T : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype T]

/-- A collection of distinct binary rows of a matrix of rank r has
    at most 2^r elements. A basis is selected from the actual columns. -/
theorem binary_row_card_le (M : Matrix P Q K)
    (hbin : ∀ p q, M p q = 0 ∨ M p q = 1) (rows : T → Q → K)
    (hinj : Injective rows) (hrow : ∀ t, ∃ p, rows t = M p) :
    Fintype.card T ≤ 2^M.rank := by
  classical
  obtain ⟨J,selected,hsel,hspan,hind⟩ := exists_linearIndependent' K M.col
  letI : Finite J := Finite.of_injective selected hsel
  letI : Fintype J := Fintype.ofFinite J
  have hcard : Fintype.card J = M.rank := by
    rw [← finrank_span_eq_card hind,hspan,Matrix.finrank_span_range_col]
  choose row hrow using hrow
  let encode : T → J → Bool := fun t j => decide (rows t (selected j) = 1)
  have hf : Injective encode := by
    intro s t hst
    apply hinj
    have hb (j : J) : M (row s) (selected j) = M (row t) (selected j) := by
      have hh := congrFun hst j
      change decide (rows s (selected j) = 1) = decide (rows t (selected j) = 1) at hh
      rw [hrow s,hrow t] at hh
      rcases hbin (row s) (selected j) with hs | hs <;>
        rcases hbin (row t) (selected j) with ht | ht <;> simp [hs,ht] at hh ⊢
    have hrestrict : ∀ x ∈ Submodule.span K (Set.range (M.col ∘ selected)),
        x (row s) = x (row t) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,rfl⟩ := hx
        exact hb j
      | zero => rfl
      | add x y _ _ hx hy => exact congrArg₂ (· + ·) hx hy
      | smul c x _ hx => exact congrArg (c * ·) hx
    funext q
    rw [hrow s,hrow t]
    exact hrestrict (M.col q) (hspan ▸ Submodule.subset_span (Set.mem_range_self q))
  simpa [Fintype.card_fun,hcard] using Fintype.card_le_of_injective encode hf

variable {A : Type*} [Fintype A]

/-- The exact binary matrix unfolding of a fixed-length language at a cut. -/
noncomputable def indicatorUnfolding (K : Type*) [Field K] (L : Set (List A))
    (n i : ℕ) : Matrix (Fin i → A) (Fin (n-i) → A) K := by
  classical
  exact fun v w => if List.ofFn v ++ List.ofFn w ∈ L then 1 else 0

theorem exists_ofFn_of_length (v : List A) {m : ℕ} (hm : v.length = m) :
    ∃ a : Fin m → A, List.ofFn a = v := by
  subst m
  exact ⟨v.get,List.ofFn_get v⟩

theorem residual_row_card_le_rank (L : Set (List A)) (n i : ℕ)
    (hL : ∀ w ∈ L, w.length = n) :
    Fintype.card (CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i) ≤
      2^(indicatorUnfolding K L n i).rank := by
  classical
  let R := CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i
  let rows : R → (Fin (n-i) → A) → K := fun p w => if List.ofFn w ∈ p.val.val then 1 else 0
  have hrep (p : R) : ∃ v, rows p = indicatorUnfolding K L n i v := by
    obtain ⟨a,ha,hr⟩ := residual_active_prefix (hL := hL) p
    obtain ⟨v,hv⟩ := exists_ofFn_of_length a ha
    refine ⟨v,?_⟩
    funext w
    simp [rows,indicatorUnfolding,hv,hr]
  have hlen (p : R) (w : List A) (hw : w ∈ p.val.val) : w.length = n-i := by
    obtain ⟨a,ha,hr⟩ := residual_active_prefix (hL := hL) p
    have h := hL _ ((hr w).mp hw)
    rw [List.length_append,ha] at h
    omega
  have hinj : Injective rows := by
    intro p q he
    apply Subtype.ext
    apply Subtype.ext
    ext w
    have ha : w ∈ p.val.val → w ∈ q.val.val := by
      intro hw
      obtain ⟨u,hu⟩ := exists_ofFn_of_length w (hlen p w hw)
      have hh := congrFun he u
      simpa [rows,hu,hw,eq_comm] using hh
    have hb : w ∈ q.val.val → w ∈ p.val.val := by
      intro hw
      obtain ⟨u,hu⟩ := exists_ofFn_of_length w (hlen q w hw)
      have hh := congrFun he.symm u
      simpa [rows,hu,hw,eq_comm] using hh
    exact ⟨ha,hb⟩
  apply binary_row_card_le (indicatorUnfolding K L n i) _ rows hinj hrep
  intro v w
  by_cases h : List.ofFn v ++ List.ofFn w ∈ L <;> simp [indicatorUnfolding,h]

#print axioms binary_row_card_le
#print axioms residual_row_card_le_rank

end Width
