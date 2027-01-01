import Article.Stability

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

def singleError (q : ℕ) (H : Mat I) := hq q*‖errors q H‖

theorem index_one (a : 2≤q) (n : Fintype.card I=q) (t : Torus o H)
    (b : singleError q H < 1/100) :
    ∃ K, Seed q 1 o K ∧ Snap q (8*singleError q H) o H K ∧
      ‖H-K‖ ≤ 8*singleError q H/q := by
  have p : 0<q := by omega
  have g := (error_le (norm_nonneg _)).mp (le_refl ‖errors q H‖)
  have y : ‖errors q H‖ ≤ singleError q H := le_mul_of_one_le_left
    (norm_nonneg _) (hq_ge a)
  have u := (norm_nonneg _).trans y
  have d (i j) : ‖H i j^q-1‖≤4*singleError q H := by
    by_cases l : i=o
    · simp [l,t.row,u]
    have z := remainder1 p n (t.on i) ⟨o,t.col i⟩ j
    have h := g i o l
    rw [show quot (H i) (H o)=H i by ext;simp [quot,t.row]] at h
    have k : cost (H i) (q-1)+1≤Real.exp (singleError q H) :=
      h.cumulative (n:=q-1) (by omega)
    linarith [exp_le u (by linarith)]
  obtain ⟨K,r⟩ := snap_exists p t d
  rw [show 2*(4*singleError q H)=8*singleError q H by ring] at r
  refine ⟨K,⟨r.torus,r.powers,?_⟩,r,r.bound (by linarith) p⟩
  intro i j k
  refine rounded (quot_on (t.on i) (t.on j)) (g _ _ k) p (norm_nonneg _)
    (by linarith) (by simpa using n : Fintype.card I=1*q) (by decide)
    (quot_root (r.powers _) (r.powers _)) ?_
  exact fun l => by linarith [r.ratios t i j l]

theorem single_global (a : 2≤q) (n : Fintype.card I=q) (t : Torus o H)
    (h : (locus q o).Nonempty) : distance q o H ≤ 200*hq q*‖errors q H‖ := by
  have u : 0 ≤ singleError q H := mul_nonneg (by linarith [hq_ge a]) (norm_nonneg _)
  rw [mul_assoc]
  change distance q o H ≤ 200*singleError q H
  by_cases b : singleError q H < 1/100
  · obtain ⟨K,w,_,r⟩ := index_one a n t b
    have m := r.trans (div_le_self (by linarith)
      (by exact_mod_cast (show 1≤q by omega) : (1:ℝ)≤q))
    linarith [distance_le w.exact H]
  linarith [diameter t h]

theorem single_empty (a : 2≤q) (n : Fintype.card I=q) (t : Torus o H)
    (h : locus q o=∅) : 1/(100*hq q) ≤ ‖errors q H‖ := by
  have u := hq_ge a
  rw [div_le_iff₀ (by linarith)]
  by_contra! b
  obtain ⟨K,k,_⟩ := index_one a n t (by unfold singleError;linarith)
  exact Set.notMem_empty K (h ▸ (show K∈locus q o from k.exact))

theorem single_exact (a : 2≤q) (n : Fintype.card I=q) :
    Solution q o H ↔ Seed q 1 o H := by
  refine ⟨fun k => ?_,Seed.exact⟩
  have u : singleError q H=0 := by rw [singleError,error_zero.mpr k.2,norm_zero,mul_zero]
  obtain ⟨K,l,w,_⟩ := index_one a n k.1 (by rw [u];norm_num)
  rw [u,mul_zero] at w
  rwa [w.zero (by omega)]
#print axioms single_global

end
end PhasePowers
