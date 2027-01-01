import Article.Triangular

namespace Multislice.Hook
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1460000
variable {n d : ℕ}

open MvPolynomial
variable (R : Type) [CommRing R]
abbrev Var (n : ℕ) := Fin n × Fin n
def entry (σ : Sn n) (i : Var n) : R := if σ i.1=i.2 then 1 else 0

def evaluate (n : ℕ) : MvPolynomial (Var n) R →ₗ[R] (Sn n → R) :=
  LinearMap.pi fun σ => (MvPolynomial.aeval (entry R σ)).toLinearMap

theorem value (p : MvPolynomial (Var n) R) (σ : Sn n) :
    evaluate R n p σ = MvPolynomial.eval (entry R σ) p := by
  change MvPolynomial.aeval (entry R σ) p = _
  simp [MvPolynomial.aeval_eq_eval]

def polynomials (n d : ℕ) :=
  Submodule.map (evaluate R n) (restrictTotalDegree (Var n) R d)

theorem indicator_eval (x : Sn n) (T : Finset (Fin n)) :
    evaluate R n (∏ i∈T, X (i,x i)) = indicator R x T := by
  funext y
  rw [value,map_prod]
  simp only [eval_X,entry,prod_ite_zero,prod_const_one,Cylinder,indicator]
  congr 1

theorem express : rows R n d ≤ polynomials R n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ,T,k,rfl⟩
  rcases subsingleton_or_nontrivial R with h|h
  · rw [Subsingleton.elim (indicator R σ T) 0];exact Submodule.zero_mem _
  refine ⟨_,(mem_restrictTotalDegree _ _ _).mpr ?_,indicator_eval R σ T⟩
  apply (totalDegree_finsetProd _ _).trans
  simpa only [totalDegree_X,sum_const,smul_eq_mul,mul_one] using k

theorem single_value (s : Var n →₀ ℕ) (b : R) (σ : Sn n) :
    evaluate R n (monomial s b) σ =
      if (∀ i∈s.support, σ i.1=i.2) then b else 0 := by
  rw [value,eval_monomial,Finsupp.prod]
  split
  next e =>
    rw [prod_eq_one (by intro i hi;rw [entry,ite_eq_left (e _ hi),one_pow]),mul_one]
  next e =>
    push Not at e
    obtain ⟨i,hi,n⟩ := e
    rw [prod_eq_zero hi (by rw [entry,ite_eq_right n,zero_pow (Finsupp.mem_support_iff.mp hi)]),mul_zero]

theorem monomial_in (s : Var n →₀ ℕ) (b : R) (k : (s.sum fun _ e => e) ≤ d) :
    evaluate R n (monomial s b) ∈ rows R n d := by
  by_cases h : ∃ σ : Sn n, ∀ i∈s.support, σ i.1=i.2
  · obtain ⟨x,e⟩ := h
    let T := s.support.image Prod.fst
    have l : T.card ≤ d := by
      have u := sum_le_sum (s:=s.support) (f:=fun _ => (1:ℕ)) (g:=fun i => s i)
        (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      rw [sum_const,smul_eq_mul,mul_one] at u
      exact card_image_le.trans (u.trans k)
    have eq : evaluate R n (monomial s b) = b • indicator R x T := by
      funext y
      have f : (∀ i∈s.support, y i.1=i.2) ↔ Cylinder x T y := by
        constructor
        · intro p i hi
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
          exact (p _ ha).trans (e _ ha).symm
        exact fun p i hi => (p _ (mem_image_of_mem Prod.fst hi)).trans (e i hi)
      rw [single_value,Pi.smul_apply,indicator]
      simp only [f];split <;> simp
    rw [eq]
    exact (rows R n d).smul_mem _ (generator R _ l)
  have e : evaluate R n (monomial s b) = 0 := by
    funext y
    rw [single_value,ite_eq_right (fun k => h ⟨y,k⟩)];rfl
  rw [e];exact Submodule.zero_mem _

theorem tested : polynomials R n d ≤ rows R n d := by
  rintro _ ⟨p,hp,rfl⟩
  have d' := (mem_restrictTotalDegree _ _ p).mp hp
  rw [MvPolynomial.totalDegree,Finset.sup_le_iff] at d'
  rw [p.as_sum,map_sum]
  exact Submodule.sum_mem _ fun s hs => monomial_in R s _ (d' s hs)

theorem H12 : polynomials R n d = checks R n d := le_antisymm
  ((tested R).trans (correct R)) ((equality R).ge.trans (express R))

theorem field_dimension (K : Type) [Field K] :
    Module.finrank K (polynomials K n d) = Fintype.card (Pivots n d) := by
  rw [H12,(split K n d).finrank_eq,Module.finrank_pi]

#print axioms H12
#print axioms field_dimension

end
end Multislice.Hook
