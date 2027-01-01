import Article.Main

namespace PhasePowers
open Matrix
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {q : ℕ} {o : I} {H : Mat I} {ε δ : ℝ}

/-- Both sets of unnormalized Gram entries, using the usual column order. -/
theorem gram_residual (t : Torus o H) (e : 0 ≤ ε) :
    residual q H ≤ ε ↔ ∀ k : ℕ, 0<k → k<q → ∀ i j, i≠j →
    ‖(powers H k * (powers H k)ᴴ) i j‖ ≤ ε ∧
    ‖((powers H k)ᴴ * powers H k) i j‖ ≤ ε := by
  have col (k : ℕ) (i j : I) : ((powers H k)ᴴ * powers H k) i j = sums (tr H) k j i := by
    rw [←gram_entry t.flip.on, Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [residual_le e]
  simp only [gram_entry t.on,col]
  exact ⟨fun h k a b i j d => ⟨h.1 i j d k a b,h.2 j i d.symm k a b⟩,
    fun h => ⟨fun i j d k a b => (h k a b i j d).1,fun i j d k a b => (h k a b j i d.symm).2⟩⟩

theorem odd_seed_bounds (a : 2≤q) (n : Fintype.card I=2*q) (p : Odd q) (t : Torus o H) :
    ((seeds q o).Nonempty → (Metric.infDist H (seeds q o))^2 ≤
      64000000*(q:ℝ)^2*(q-1)*residual q H) ∧
    (seeds q o=∅ → 1/(16000000*(q:ℝ)^2*(q-1)) ≤ residual q H) := by
  have eq : locus q o = seeds q o := Set.ext fun _ => odd_classification a n p
  rw [←eq]
  exact ⟨original_global a n t,empty_original a n t⟩

theorem Ready.simple_nearest (d : Ready q ε δ o H) (s : ∀ i, ‖product (H i)-1‖ ≤ 64*δ) :
    ∃ K, Seed q 2 o K ∧ ‖H-K‖ ≤ 130*δ/q ∧
    ∀ i j, ∀ z : ℂ, z^q=1 → z≠K i j → ‖H i j-K i j‖ < ‖H i j-z‖ := by
  obtain ⟨K,m,u⟩ := d.simple s
  exact ⟨K,m,u.bound (by linarith [d.dn]) d.pos,
    fun i j _ => u.unique d.pos (by linarith [d.ds]) i j⟩

theorem single_nearest (a : 2≤q) (n : Fintype.card I=q) (t : Torus o H)
    (b : hq q*‖errors q H‖ < 1/100) :
    ∃ K, Seed q 1 o K ∧ ‖H-K‖ ≤ 8*hq q*‖errors q H‖/q ∧
    ∀ i j, ∀ z : ℂ, z^q=1 → z≠K i j → ‖H i j-K i j‖ < ‖H i j-z‖ := by
  obtain ⟨K,m,u,v⟩ := index_one a n t b
  rw [mul_assoc]
  exact ⟨K,m,v,fun i j _ => u.unique (by omega) (by unfold singleError; linarith) i j⟩

open Finset

/-- The original, unrounded quotient list has exactly one entry per disk. -/
theorem single_disk (a : 2≤q) (n : Fintype.card I=q) (t : Torus o H)
    (b : hq q*‖errors q H‖ < 1/100) (i j : I) (ne : i≠j) (z : ℂ) (h : z^q=1) :
    (univ.filter fun l => (q:ℝ)*‖quot (H i) (H j) l-z‖ < 1/4).card=1 := by
  obtain ⟨K,m,r,_⟩ := index_one a n t b
  let v := quot (H i) (H j)
  let x := quot (K i) (K j)
  have w := m.balanced i j ne
  have p : 0<q := by omega
  have k (l) : q*‖v l-x l‖ < 1/4 := by
    change singleError q H < 1/100 at b
    unfold v x
    linarith [r.ratios t i j l]
  have d : (univ.filter fun l => (q:ℝ)*‖v l-z‖ < 1/4) = univ.filter (fun l => x l=z) := by
    refine filter_congr fun l _ => ⟨?_,?_⟩
    · intro c
      by_contra vne
      have hx : x l^q=1 := w.1 l (mem_univ l)
      have g := spacing p (root_unit p On.one hx) (root_unit p On.one h) (hx.trans h.symm) vne
      have f := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (x l) (v l) z)
        (Nat.cast_nonneg (α:=ℝ) q)
      rw [norm_sub_rev (x l) (v l)] at f
      linarith [k l]
    intro u;rw [←u];exact k l
  exact (congrArg Finset.card d).trans (w.2 z h)

#print axioms single_disk
#print axioms gram_residual
#print axioms odd_seed_bounds
#print axioms Ready.simple_nearest
#print axioms single_nearest
end
end PhasePowers
