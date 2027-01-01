import Article.Energy
import Article.Trace

namespace OrthoColor
open Finset
open scoped Matrix
noncomputable section
set_option maxHeartbeats 610000
variable {n d c : ℕ}

namespace Coloring

variable (C : Coloring n d c)

theorem herm_offset (a : Fin c) : (offset (C.P a))ᴴ = offset (C.P a) := by
  simp [offset,mean,cf_herm (C.herm a)]

theorem herm_cf (a : Fin c) (s : Vertex n) :
    (cf (C.P a) s)ᴴ = cf (C.P a) s := cf_herm (C.herm a) s

theorem trace_loss (a : Fin c) :
    tr (loss (C.P a)) = (bal n).card * tr (offset (C.P a) * offset (C.P a)) +
      ∑ s ∈ univ.erase ∅, ((n:ℝ)*shift s) * tr (cf (C.P a) s * cf (C.P a) s) := by
  simp only [loss,tr_add,tr_sum,tr_smul]

theorem term_nonneg (dn : 4 ∣ n) (hn : 0 < n) (a : Fin c) (s : Vertex n) :
    0 ≤ ((n:ℝ)*shift s) * tr (cf (C.P a) s * cf (C.P a) s) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (min_level dn hn.ne' s).1)
    (tr_nonneg (C.herm_cf _ _))

theorem loss_nonneg (dn : 4 ∣ n) (hn : 0 < n) (a : Fin c) : 0 ≤ tr (loss (C.P a)) := by
  rw [C.trace_loss]
  exact add_nonneg (mul_nonneg (bal_pos n).le (tr_nonneg (C.herm_offset _)))
    (sum_nonneg (fun s _ => C.term_nonneg dn hn a s))

include C in
theorem bound (dn : 4 ∣ n) (hn : 0 < n) (hd : 0 < d) : n ≤ c := by
  have even := dvd_trans (by decide : 2 ∣ 4) dn
  have h := congrArg tr (C.total_loss even)
  rw [tr_sum,tr_smul,tr_one] at h
  have h0 : 0 ≤ ∑ a, tr (loss (C.P a)) := sum_nonneg fun _ _ => C.loss_nonneg dn hn _
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [h] at h0
  have le := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h0 hp) (bal_pos n)
  exact_mod_cast (sub_nonneg.mp le)

variable (Q : Coloring n d n)

theorem equality (dn : 4 ∣ n) (hn : 0 < n) (a : Fin n) :
    (n:ℝ) • mean (Q.P a) = 1 ∧
    ∀ s : Vertex n, s ≠ ∅ → s.card ≠ 2 → sᶜ.card ≠ 2 → cf (Q.P a) s = 0 := by
  have even := dvd_trans (by decide : 2 ∣ 4) dn
  have h := congrArg tr (Q.total_loss even)
  rw [tr_sum,tr_smul,sub_self,mul_zero,zero_mul] at h
  have hz := (sum_eq_zero_iff_of_nonneg (fun b _ => Q.loss_nonneg dn hn b)).mp h a (mem_univ _)
  rw [Q.trace_loss,add_eq_zero_iff_of_nonneg
    (mul_nonneg (bal_pos n).le (tr_nonneg (Q.herm_offset a)))
    (sum_nonneg (fun s _ => Q.term_nonneg dn hn a s))] at hz
  refine ⟨sub_eq_zero.mp (tr_strict (Q.herm_offset a)
    ((mul_eq_zero.mp hz.1).resolve_left (bal_pos n).ne')),?_⟩
  intro s hs h2 h3
  have e := (sum_eq_zero_iff_of_nonneg (fun i _ => Q.term_nonneg dn hn a i)).mp hz.2 s
    (mem_erase.mpr ⟨hs,mem_univ _⟩)
  have ne : shift s ≠ 0 := fun h => ((min_level dn hn.ne' s).2 h).elim h2 h3
  exact tr_strict (Q.herm_cf a s)
    ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by exact_mod_cast hn.ne') ne))

end Coloring
end
end OrthoColor
