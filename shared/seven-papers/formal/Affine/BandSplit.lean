import Affine.BandJunta
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {p : Cube κ →ₗ[Bit] Cube ι} {k : ℕ} {f : Cube ι → ℝ}

lemma square_kernel (hf : Boolean f) (z : Cube ι → ℝ) :
    ∑ u, ∑ v, ft f u * ft f v * z (u+v) = z 0 := by
  let w (a : Cube ι × Cube ι) := ft f a.1 * ft f a.2
  let s (a : Cube ι × Cube ι) := a.1+a.2
  have he : (fun x => ∑ a, w a * ch (s a) x) = ch 0 := by
    funext x
    rw [Fintype.sum_prod_type, ch_zero, ← hf x, expansion f x, sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    dsimp [w,s]
    rw [ch_add]; ring
  have hh (v : Cube ι) := ft_synthesis w s v
  simp_rw [he, ft_ch] at hh
  calc
    _ = ∑ a, w a * z (s a) := (Fintype.sum_prod_type _).symm
    _ = ∑ v, (∑ a, if s a = v then w a else 0) * z v := by
      simp only [sum_mul]
      rw [sum_comm]
      simp
    _ = _ := by simp_rw [← hh]; simp

lemma cancel_pair (u v : Cube ι) : u + v + v = u := by simp [add_assoc]

lemma unique_center (hp : Separated p (4*k)) {u : Cube ι} {a b : Cube κ}
    (ha : wt (u+p a) ≤ 2*k) (hb : wt (u+p b) ≤ 2*k) : a = b := by
  by_contra hn
  have h := hp (a+b) (mt (add_zero_iff a b).mp hn)
  have hl := (wt_add _ _).trans (Nat.add_le_add ha hb)
  rw [add_add_add_comm, self_add, zero_add, ← map_add] at hl
  omega

def mix (f : Cube ι → ℝ) (c : Cube ι → Cube κ) (l : Cube ι → Cube ι)
    (t : Cube κ) (x : Cube ι) := ∑ u, ft f u * ch (c u) t * ch (l u) x

lemma mix_low {c : Cube ι → Cube κ} {l : Cube ι → Cube ι}
    (hl : ∀ u, ft f u ≠ 0 → wt (l u) ≤ k) (t : Cube κ) : DegreeLE (mix f c l t) k := by
  intro v hv
  unfold mix at hv
  rw [ft_synthesis] at hv
  by_contra hn
  apply hv
  apply sum_eq_zero
  intro u _
  split
  · rename_i he
    by_cases h : ft f u = 0
    · simp [h]
    exact (hn (he ▸ hl u h)).elim
  · rfl

lemma mix_boolean (hf : Boolean f) (hp : Separated p (4*k)) {c : Cube ι → Cube κ}
    (hc : ∀ u, ft f u ≠ 0 → wt (u+p (c u)) ≤ k) (t : Cube κ) :
    Boolean (mix f c (fun u => u+p (c u)) t) := by
  classical
  have hd : ∀ u, ∃ a, (∃ b, wt (u+p b) ≤ 2*k) → wt (u+p a) ≤ 2*k := by
    intro u
    by_cases h : ∃ b, wt (u+p b) ≤ 2*k
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0, fun hh => (h hh).elim⟩
  choose d hd using hd
  have hz : d 0 = 0 := unique_center hp (hd 0 ⟨0,by simp⟩) (by simp)
  intro x
  let z (u : Cube ι) := ch (d u) t * ch (u+p (d u)) x
  have hzero : z 0 = 1 := by simp [z,hz]
  rw [← hzero, ← square_kernel hf z, mix, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases hu : ft f u = 0
  · simp [hu]
  by_cases hv : ft f v = 0
  · simp [hv]
  have hlow := (wt_add _ _).trans (Nat.add_le_add (hc u hu) (hc v hv))
  rw [add_add_add_comm, ← map_add, ← two_mul] at hlow
  have hh := unique_center hp (hd _ ⟨_,hlow⟩) hlow
  dsimp [z]
  rw [hh, map_add, add_add_add_comm u v, ch_add (c u), ch_add (u+_)]
  ring

lemma recover {c : Cube ι → Cube κ} (p : Cube κ →ₗ[Bit] Cube ι)
    (f : Cube ι → ℝ) (u : Cube ι) :
    (𝔼 t, ft (mix f c (fun v => v+p (c v)) t) (u+p (c u)) * ch (c u) t) = ft f u := by
  unfold mix
  simp only [ft_synthesis, sum_mul, expect_sum_comm]
  rw [sum_eq_single u]
  · simp [mul_assoc]
  · intro v _ hn
    by_cases he : v+p (c v) = u+p (c u)
    · have hc : c v ≠ c u := fun h => hn (add_right_cancel (by simpa only [h] using he :
          v + p (c u) = u + p (c u)))
      simp [he,mul_assoc,← ch_add,← mul_expect,ch_mean,add_zero_iff,hc]
    simp [he]
  · simp

def budget (r k : ℕ) := 2^r * (k * 2^(k-1))

/-- The same set of raw coordinates suffices after decoding every occupied band. -/
theorem split_junta (hf : Boolean f) (hp : Separated p (4*k)) (hb : InBands p k f) :
    ∃ J : Finset ι, J.card ≤ budget (Fintype.card κ) k ∧
      ∀ u, ft f u ≠ 0 → ∃ a, wt (u+p a) ≤ k ∧ sites (u+p a) ⊆ J := by
  classical
  have hc : ∀ u, ∃ a, ft f u ≠ 0 → wt (u+p a) ≤ k := by
    intro u
    by_cases h : ft f u ≠ 0
    · exact ⟨(hb u h).choose,fun _ => (hb u h).choose_spec⟩
    exact ⟨0, fun hn => (h hn).elim⟩
  choose c hc using hc
  let l := fun u => u+p (c u)
  let q := mix f c l
  choose J hJ hs using fun t => junta (mix_boolean hf hp hc t) (mix_low hc t)
  refine ⟨univ.biUnion J,card_biUnion_le.trans ?_,?_⟩
  · apply (sum_le_sum (fun t _ => hJ t)).trans
    simp [Cube, budget, ZMod.card]
  intro u hu
  refine ⟨c u,hc u hu,?_⟩
  have hex : ∃ t, ft (q t) (l u) ≠ 0 := by
    by_contra! hn
    apply hu
    rw [← recover (c:=c) p f u]
    change (𝔼 t, ft (q t) (l u) * _) = _
    simp [hn]
  obtain ⟨t,ht⟩ := hex
  exact fun _ hi => mem_biUnion.mpr ⟨t,mem_univ _,hs t _ ht hi⟩

#print axioms split_junta

end
end Affine.Band
