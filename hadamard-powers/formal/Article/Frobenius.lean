import Article.Derivative

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

open Matrix

theorem gram_trace (M : Matrix I I ℂ) :
    ((M*Mᴴ).trace).re=∑ i,∑ j,‖M i j‖^2 := by
  rw [trace,Complex.re_sum]
  apply sum_congr rfl;intro i _
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl;intro j _
  rw [Matrix.conjTranspose_apply]
  change (M i j * conj (M i j)).re=_
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem swap_trace (M : Matrix I I ℂ) :
    ((M*Mᴴ)*(M*Mᴴ)).trace=((Mᴴ*M)*(Mᴴ*M)).trace := by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem col_entry (u : Cells H) (k : ℕ) (i h : I) :
    ((powers H k)ᴴ*powers H k) i h=sums (tr H) k h i := by
  rw [Matrix.mul_apply,sums]
  apply sum_congr rfl;intro j _
  rw [Matrix.conjTranspose_apply]
  change conj (H j i^k) * H j h^k=(H j h/H j i)^k
  rw [((u j i).pow k).star,div_pow,div_eq_mul_inv,mul_comm]

theorem gram_squares (u : Cells H) (k : ℕ) :
    ∑ i,∑ j,‖sums H k i j‖^2=∑ i,∑ j,‖sums (tr H) k i j‖^2 := by
  have a := gram_trace (powers H k*(powers H k)ᴴ)
  have b := gram_trace ((powers H k)ᴴ*powers H k)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,swap_trace] at a
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at b
  simp only [gram_entry u] at a
  simp only [col_entry u] at b
  rw [←a,b,sum_comm]

def rowSq (H : Mat I) (k : ℕ) (i : I) := ∑ j∈univ.erase i,‖sums H k i j‖^2
theorem rowSq_n (H : Mat I) (k : ℕ) (i : I) : 0≤rowSq H k i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem off_energy (u : Cells H) (k : ℕ) :
    ∑ i,rowSq H k i=∑ i,rowSq (tr H) k i := by
  have m (K : Mat I) (t : Cells K) (i) :
      ∑ j,‖sums K k i j‖^2=rowSq K k i+(Fintype.card I:ℝ)^2 := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    have g : sums K k i i=Fintype.card I := by simp [sums,quot,fun j => (t i j).nz]
    rw [g,Complex.norm_natCast];rfl
  have w := gram_squares u k
  simp only [m H u,m (tr H) (fun i j => u j i),sum_add_distrib] at w
  exact add_right_cancel w

theorem off_lower (u : Cells H) (k : ℕ) (d : i≠h) :
    2*‖sums H k i h‖^2 ≤ ∑ j,rowSq H k j := by
  have b (x y : I) (m : x≠y) : ‖sums H k x y‖^2 ≤ rowSq H k x :=
    single_le_sum (f:=fun j => ‖sums H k x j‖^2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨m.symm,mem_univ _⟩)
  have r := sum_le_sum_of_subset_of_nonneg (f:=rowSq H k) (subset_univ {i,h}) (fun j _ _ => rowSq_n _ _ _)
  rw [sum_insert (by simp [d]),sum_singleton] at r
  have t := b h i d.symm
  rw [sums_symm u k i h,Complex.norm_conj] at t
  linarith [b i h d]

theorem off_upper (_e : 0≤ε) (m : Approx q ε H) {k} (p : 0<k) (a : k<q) :
    ∑ i,rowSq H k i ≤ (Fintype.card I:ℝ)*(Fintype.card I-1:ℝ)*ε^2 := by
  have b (i : I) (_ : i∈univ) : rowSq H k i ≤ ((Fintype.card I:ℝ)-1)*ε^2 := by
    have t : 1≤Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have u := sum_le_sum (s:=univ.erase i) (f:=fun j => ‖sums H k i j‖^2) (g:=fun _ => ε^2)
      (fun j h => pow_le_pow_left₀ (norm_nonneg _) (m _ _ (mem_erase.mp h).1.symm _ p a) 2)
    rwa [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,Nat.cast_sub t,
      Nat.cast_one] at u
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using sum_le_sum b

end
end PhasePowers
