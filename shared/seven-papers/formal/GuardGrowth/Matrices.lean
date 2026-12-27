import GuardGrowth.Encoding
import Width.ActiveBlock
import Width.WordRatio

namespace Width.GuardGrowth

open scoped Matrix BigOperators Classical

variable {A S G : Type*}

noncomputable def templateMatrix [Fintype A] (e : Template A S) : Matrix S S ℕ :=
  fun v u => Fintype.card {a : A // (u,a,v) ∈ e}

theorem templateMatrix_positive [Fintype A] {e : Template A S} {u v : S} :
    0 < templateMatrix e v u ↔ ∃ a, (u,a,v) ∈ e := by
  unfold templateMatrix
  rw [Fintype.card_pos_iff]
  exact ⟨fun ⟨a⟩ => ⟨a.val,a.property⟩, fun ⟨a,ha⟩ => ⟨⟨a,ha⟩⟩⟩

theorem templateMatrix_oneBlock [Fintype A] [Fintype S] (e : ℕ → Template A S) (i : ℕ) :
    templateMatrix (e i) = block (templateEdges e) i 1 := by
  ext v u
  rw [block_one_count (E := templateEdges e) i u v]
  exact Fintype.card_congr (Equiv.refl {a : A // (u,a,v) ∈ e i})

theorem templateWord_block [Fintype A] [Fintype S] (e : ℕ → Template A S) (n : ℕ) :
    matrixWord (fun i => templateMatrix (e i)) n = block (templateEdges e) 0 n := by
  induction n with
  | zero =>
    ext v u
    simp [matrixWord, block_zero, Matrix.one_apply]
  | succ n ih =>
    rw [matrixWord, ih, templateMatrix_oneBlock, block_add (templateEdges e) 0 n 1, Nat.zero_add]

noncomputable def matrixLift (g h : G) (P : Matrix S S ℕ) : Matrix (G × S) (G × S) ℕ :=
  fun v u => if v.1 = h ∧ u.1 = g then P v.2 u.2 else 0

section

variable [Fintype G] [Fintype S]

theorem matrixLift_mul (g h k : G) (P Q : Matrix S S ℕ) :
    matrixLift h k P * matrixLift g h Q = matrixLift g k (P * Q) := by
  ext ⟨v,j⟩ ⟨u,i⟩
  by_cases hv : v = k <;> by_cases hu : u = g <;>
    simp [matrixLift, Matrix.mul_apply, Fintype.sum_prod_type, hv, hu, ← ite_and]

theorem matrixLift_mul_ne (g h h' k : G) (hne : h ≠ h') (P Q : Matrix S S ℕ) :
    matrixLift h' k P * matrixLift g h Q = 0 := by
  ext ⟨v,j⟩ ⟨u,i⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z = h
  · subst z
    simp [matrixLift, hne]
  · simp [matrixLift, hz]

end

def entrySum [Fintype S] (P : Matrix S S ℕ) : ℕ := ∑ v, ∑ u, P v u

theorem entrySum_mul_le [Fintype S] (P Q : Matrix S S ℕ) :
    entrySum (P*Q) ≤ entrySum P * entrySum Q := by
  have he : entrySum (P*Q) = ∑ j, (∑ v, P v j) * ∑ u, Q j u := by
    simp only [entrySum, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ v : S, ∑ j : S, ∑ u : S, P v j * Q j u :=
        Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
      _ = ∑ j : S, ∑ v : S, ∑ u : S, P v j * Q j u := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [he]
  calc
    _ ≤ ∑ j, (∑ v, P v j) * entrySum Q := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun v => ∑ u, Q v u)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_comm]; rfl

theorem entrySum_lift [Fintype G] [Fintype S] (g h : G) (P : Matrix S S ℕ) :
    entrySum (matrixLift g h P) = entrySum P := by
  simp [entrySum, matrixLift, Fintype.sum_prod_type, ite_and]

theorem entrySum_mul_left_lower [Fintype S] (P Q : Matrix S S ℕ)
    (h : ∀ v u, 0 < Q v u → 1 ≤ ∑ k, P k v) : entrySum Q ≤ entrySum (P*Q) := by
  have he : entrySum (P*Q) = ∑ v, ∑ u, (∑ k, P k v)*Q v u := by
    simp only [entrySum, Matrix.mul_apply, Finset.sum_mul]
    calc
      _ = ∑ k : S, ∑ v : S, ∑ u : S, P k v * Q v u :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ v : S, ∑ k : S, ∑ u : S, P k v * Q v u := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [he]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro u _
  by_cases hz : Q v u = 0
  · simp [hz]
  · simpa using Nat.mul_le_mul_right (Q v u) (h v u (Nat.pos_of_ne_zero hz))

theorem entrySum_mul_right_lower [Fintype S] (P Q : Matrix S S ℕ)
    (h : ∀ v u, 0 < P v u → 1 ≤ ∑ k, Q u k) : entrySum P ≤ entrySum (P*Q) := by
  have he : entrySum (P*Q) = ∑ v, ∑ u, P v u * (∑ k, Q u k) := by
    simp only [entrySum, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [he]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro u _
  by_cases hz : P v u = 0
  · simp [hz]
  · simpa using Nat.mul_le_mul_left (P v u) (h v u (Nat.pos_of_ne_zero hz))

#print axioms templateWord_block
#print axioms matrixLift_mul
#print axioms matrixLift_mul_ne

end Width.GuardGrowth
