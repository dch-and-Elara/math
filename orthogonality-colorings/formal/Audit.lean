import Article
open OrthoColor
open scoped Matrix

-- Independent quantifiers and the original real sign vectors.
abbrev V (n : ℕ) := {x : Fin n → ℝ // ∀ i, x i = 1 ∨ x i = -1}
def QPaint (n D c : ℕ) : Prop :=
  ∃ F : V n → Fin c → Matrix (Fin D) (Fin D) ℂ,
    (∀ x a, (F x a)ᴴ = F x a) ∧
    (∀ x a, F x a * F x a = F x a) ∧
    (∀ x, ∑ a, F x a = 1) ∧
    (∀ x y, ∑ i, x.val i * y.val i = 0 → ∀ a, F x a * F y a = 0)

example {n D c : ℕ} : 12 ≤ n → 4 ∣ n → 1 ≤ D → QPaint n D c → n ≤ c :=
  lower_bound

example {n D : ℕ} : 12 ≤ n → 4 ∣ n → 1 ≤ D → (QPaint n D n ↔ n ∣ D) :=
  optimal

example {n D : ℕ} (hn : 12 ≤ n) (hd : 4 ∣ n) (hD : 1 ≤ D) :
    IsLeast {c | QPaint n D c} (chromatic n D) ∧
    n ≤ chromatic n D ∧ (chromatic n D = n ↔ n ∣ D) :=
  ⟨least (by omega) D,dimension_theorem hn hd hD⟩

example {n k D : ℕ} (hn : 12 ≤ n) (h : 4 ∣ n) (lo : n*k < D) (hi : D < n*(k+1)) :
    n < chromatic n D := gap hn h k lo hi

example : QPaint 12 24 12 := (optimal (by decide) (by decide) (by decide)).mpr (by decide)
example : ¬ QPaint 12 13 12 := fun h =>
  (by decide : ¬(12 ∣ 13)) ((optimal (by decide) (by decide) (by decide)).mp h)
example : ¬ QPaint 12 12 11 := fun h =>
  (by decide : ¬(12 ≤ 11)) (lower_bound (by decide) (by decide) (by decide) h)

#print axioms OrthoColor.dimension_theorem
#print axioms OrthoColor.Coloring.formula
#print axioms OrthoColor.Coloring.full_projection
#print axioms OrthoColor.Blocks.partial_unitary
#print axioms OrthoColor.optimal
#print axioms OrthoColor.gap
#print axioms OrthoColor.one_extra

example {n D : ℕ} (S : Solution n D) (dn : 4 ∣ n) (hn : 12 ≤ n) :
    ∃ B : Fin n → Op D, (∀ i, (B i)ᴴ=B i) ∧
    (∀ i j, i≠j → ((n:ℝ)⁻¹ • S.X i j) * ((n:ℝ)⁻¹ • S.X i j) = B i + B j) ∧
    (∑ i, B i) = ((n:ℝ)^2)⁻¹ • (1 : Op D) ∧
    Blocks S (fun i => (n:ℝ)^2 • B i) := S.lemma_two (by omega) (by omega)
#print axioms Solution.lemma_two
#print axioms Coloring.original_coefficients
