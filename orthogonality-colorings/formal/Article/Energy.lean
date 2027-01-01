import Article.Walsh
import Article.Spectrum

/-! A matrix-valued sum-of-squares identity for the spectral bound.
At equality every term of positive weight vanishes separately. -/
namespace OrthoColor
open Finset
open scoped symmDiff Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {n d c : ℕ}

@[simp] theorem diff_empty (x : Vertex n) : x ∆ (∅:Vertex n) = x := by ext; simp [mem_symmDiff]
@[simp] theorem empty_diff (x : Vertex n) : (∅:Vertex n) ∆ x = x := by ext; simp [mem_symmDiff]
@[simp] theorem χ_at_empty (s : Vertex n) : χ s ∅ = 1 := by simp [χ_count]

def mean (f : Vertex n → Op d) := cf f ∅
def offset (f : Vertex n → Op d) := (n:ℝ) • mean f - 1
def loss (f : Vertex n → Op d) :=
  ((bal n).card:ℝ) • (offset f * offset f) +
    ∑ s ∈ univ.erase ∅, ((n:ℝ)*shift s) • (cf f s * cf f s)

namespace Coloring
variable (C : Coloring n d c) (a : Fin c)

theorem parseval : ∑ s, cf (C.P a) s * cf (C.P a) s = mean (C.P a) := by
  have e := product (C.P a) ∅ ∅
  have h : (fun x => C.P a x * C.P a (x ∆ ∅)) = C.P a := by
    funext x
    simp [C.idem]
  rw [h] at e
  simpa only [mean,empty_diff,χ_at_empty,one_smul] using e.symm

theorem correlation (dn : 2 ∣ n) {z : Vertex n} (hz : z ∈ bal n) :
    ∑ s, χ s z • (cf (C.P a) s * cf (C.P a) s) = 0 := by
  have e := product (C.P a) ∅ z
  have h : (fun x => C.P a x * C.P a (x ∆ z)) = fun _ => 0 :=
    funext (fun x => C.edge a x _ (adjacent dn hz x))
  rw [h,cf_zero] at e
  simpa only [empty_diff] using e.symm

theorem spectral (dn : 2 ∣ n) :
    ∑ s, eig s • (cf (C.P a) s * cf (C.P a) s) = 0 := by
  simp only [eig,sum_smul]
  rw [sum_comm]
  exact sum_eq_zero fun z hz => C.correlation a dn hz

theorem energy (dn : 2 ∣ n) :
    ∑ s, shift s • (cf (C.P a) s * cf (C.P a) s) = ((bal n).card:ℝ) • mean (C.P a) := by
  simp only [shift,add_smul,mul_smul,sum_add_distrib,←smul_sum,C.spectral a dn,C.parseval a,
    smul_zero,add_zero]

theorem loss_eq (dn : 2 ∣ n) :
    loss (C.P a) = ((bal n).card:ℝ) • (1 - (n:ℝ) • mean (C.P a)) := by
  have h := C.energy a dn
  rw [←add_sum_erase _ _ (mem_univ (∅:Vertex n)),shift_zero] at h
  unfold loss
  simp_rw [mul_smul (n:ℝ),←smul_sum]
  rw [eq_sub_of_add_eq' h]
  unfold offset mean
  simp only [sub_mul,mul_sub,one_mul,mul_one,mul_smul_comm,smul_mul_assoc]
  module

theorem means : ∑ a, mean (C.P a) = 1 := by
  have h (x : Vertex n) : χ x ∅ = 1 := by simp [χ_count]
  simp only [mean,cf,series,h,one_smul,←smul_sum]
  rw [sum_comm]
  simp_rw [C.cover]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,←show size n = (Fintype.card (Vertex n):ℝ) from rfl,
    inv_smul_smul₀ (size_pos n).ne']

theorem total_loss (dn : 2 ∣ n) :
    ∑ a, loss (C.P a) = (((bal n).card:ℝ) * ((c:ℝ)-n)) • (1:Op d) := by
  simp_rw [C.loss_eq _ dn]
  rw [←smul_sum,sum_sub_distrib,←smul_sum,C.means,sum_const,card_univ,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℝ,mul_smul,sub_smul]

end Coloring
end
end OrthoColor
