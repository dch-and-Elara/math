import Article.Model

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

open Matrix
def powers (H : Mat I) (k : ℕ) : Matrix I I ℂ := .of (fun i j => H i j^k)

def Grammian (q : ℕ) (H : Mat I) := ∀ k : ℕ,0<k → k<q →
    powers H k*(powers H k)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ)

theorem gram_entry (u : Cells H) (k : ℕ) (i h : I) :
    (powers H k*(powers H k)ᴴ) i h=sums H k i h := by
  rw [Matrix.mul_apply,sums]
  apply sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply]
  change H i j^k * conj (H h j^k)=(H i j/H h j)^k
  rw [((u h j).pow k).star,div_pow,div_eq_mul_inv]

theorem gram_exact (u : Cells H) : Rows q H ↔ Grammian q H := by
  constructor
  · intro t k a b
    ext i j
    rw [gram_entry u,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split
    next e =>
      subst j
      simp [sums,quot,fun l => (u i l).nz]
    next e => rw [t i j e k a b,mul_zero]
  intro r i j d k a b
  rw [←gram_entry u,r k a b,Matrix.smul_apply,Matrix.one_apply,ite_eq_right d,smul_zero]

theorem reverse_mul {M N : Matrix I I ℂ} {c : ℂ} (nc : c≠0)
    (h : M*N=c • (1:Matrix I I ℂ)) : N*M=c • (1:Matrix I I ℂ) := by
  have g : M * (c⁻¹ • N) = 1 := by rw [Matrix.mul_smul,h,inv_smul_smul₀ nc]
  have b := mul_eq_one_comm.mp g
  rw [Matrix.smul_mul] at b
  rw [←b,smul_inv_smul₀ nc]

theorem columns (a : Torus o H) (b : Rows q H) {k : ℕ} (p : 0<k) (r : k<q) :
    (powers H k)ᴴ * powers H k=(Fintype.card I:ℂ) • (1 : Matrix I I ℂ) := by
  have z : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨o⟩
  exact reverse_mul (by exact_mod_cast z.ne') ((gram_exact a.on).mp b _ p r)

theorem Solution.flip (h : Solution q o H) : Solution q o (tr H) := by
  refine ⟨h.1.flip,(gram_exact h.1.flip.on).mpr ?_⟩
  intro k p r
  have t := congrArg Matrix.transpose (columns h.1 h.2 p r)
  rw [transpose_mul,transpose_smul,transpose_one,conjTranspose_transpose,
    ←transpose_conjTranspose] at t
  exact t

theorem Solution.approx (h : Solution q o H) : Approx q 0 H := by
  intro i j d k p a
  rw [show ∑ l,quot (H i) (H j) l ^ k = 0 from h.2 i j d k p a,norm_zero]

theorem sums_symm (u : Cells H) (k : ℕ) (i h : I) : sums H k h i=conj (sums H k i h) := by
  simp only [sums,quot,map_sum,map_pow,map_div₀,fun i j => (u i j).star,inv_div_inv]

theorem Seed.twisted (a : Seed q 2 o K) (r : Admissible q o K R S) (u : On z) :
    Solution q o (twist K R S z) := by
  have k := a.torus.reverse r.1 u
  have c (i h : I) (m : i∈R) (l : h∉R) (j : ℕ) (p : 0<j) (b : j<q) :
      sums (twist K R S z) j i h=0 := by
    have g := (r.2 i m h l).vanish p b
    have n := a.exact.2 i h (by rintro rfl;contradiction) j p b
    have e (t) : quot (twist K R S z i) (twist K R S z h) t^j =
        (quot (K i) (K h) t)^j +
        if t∈S then (z^j-1)*(quot (K i) (K h) t)^j else 0 := by
      rw [cross_quot m l];split <;> ring
    unfold sums at n ⊢
    simp only [e,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
      ←Finset.mul_sum,g,n,mul_zero,add_zero]
  refine ⟨k,?_⟩
  intro i h d j p b
  by_cases m : i∈R ↔ h∈R
  · rw [sums,same_quot _ u m];exact a.exact.2 _ _ d _ p b
  rcases em (i∈R) with t|t
  · exact c _ _ t (by tauto) _ p b
  rw [sums_symm k.on,c h i (by tauto) t j p b,map_zero]

end
end PhasePowers
