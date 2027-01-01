import Article.Laws

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

def coord (M : Finset E) (e : E) : ℝ := if e∈M then 1 else 0

def evalLaw [Fintype J] (v : J → E → ℝ) : (J → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun p := ∑ j,p j • v j
  map_add' p q := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a p := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

set_option linter.deprecated false in
theorem simplex [Fintype J] : IsCompact {p : J→ℝ | Prob p} := isCompact_stdSimplex ℝ J

theorem feasible_hull {U : Type} [AddCommGroup U] [Module ℝ U] [Fintype J] (v : J→U) (y : U) :
    y∈convexHull ℝ (Set.range v) ↔ ∃ p : J→ℝ, Prob p ∧ ∑ j,p j • v j = y := by
  constructor
  · intro h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s,w,pos,t,eq⟩ := h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ t] at eq
    refine ⟨fun j => if j∈s then w j else 0,⟨fun j => ?_,?_⟩,?_⟩
    · dsimp only;split
      next h => exact pos j h
      exact le_rfl
    · simpa only [←sum_filter,filter_mem_eq_inter,univ_inter] using t
    simpa only [ite_smul,zero_smul,←sum_filter,filter_mem_eq_inter,univ_inter] using eq
  rintro ⟨p,h,rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => h.nonneg i) h.total
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

abbrev Family (E : Type) := Finset (Finset E)

variable (S : Family E)
def mean : (S → ℝ) →ₗ[ℝ] (E → ℝ) := evalLaw (fun M : S => coord M.val)

def hull : Set (E → ℝ) := mean S '' {p | Prob p}

def values (x : E→ℝ) : Set ℝ := {r | ∃ p, Prob p ∧ mean S p = x ∧ entropy p = r}
def H (x : E→ℝ) := sSup (values S x)

theorem point (p : S → ℝ) (e : E) :
    mean S p e = ∑ j : S,p j * coord j.val e := by
  change (∑ j : S,p j • coord j.val) e = _
  rw [Finset.sum_apply];rfl

theorem line (p : S → ℝ) (e : E) :
    mean S p e = ∑ j : S with e∈j.val,p j := by
  rw [point,sum_filter];simp [coord]

theorem hull_eq : hull S = convexHull ℝ (Set.range (fun i : S => coord i.val)) := by
  ext x
  rw [feasible_hull];rfl

theorem compact : IsCompact (hull S) := simplex.image (mean S).continuous_of_finiteDimensional

theorem attains {x : E→ℝ} (hx : x∈hull S) :
    ∃ p, Prob p ∧ mean S p=x ∧ entropy p = H S x := by
  obtain ⟨q,hq,hx⟩ := hx
  let T := {p | Prob p} ∩ (mean S) ⁻¹' {x}
  have hc : IsCompact T := simplex.inter_right
    (isClosed_singleton.preimage (mean S).continuous_of_finiteDimensional)
  obtain ⟨p,hp,m⟩ := hc.exists_isMaxOn ⟨q,hq,Set.mem_singleton_iff.mpr hx⟩ entropy_cont.continuousOn
  have a : mean S p=x := hp.2
  have g : IsGreatest (values S x) (entropy p) := by
    refine ⟨⟨p,hp.1,a,rfl⟩,?_⟩
    rintro _ ⟨v,w,e,rfl⟩
    exact m ⟨w,Set.mem_singleton_iff.mpr e⟩
  exact ⟨p,hp.1,a,g.csSup_eq.symm⟩

theorem below {p : S → ℝ} (h : Prob p) : entropy p ≤ H S (mean S p) := by
  have m : IsCompact (entropy '' {p : S → ℝ | Prob p}) := simplex.image entropy_cont
  exact le_csSup (m.bddAbove.mono (by
    rintro _ ⟨q,g,_,rfl⟩
    exact ⟨q,g,rfl⟩)) ⟨p,h,rfl,rfl⟩

variable {S} {x : E→ℝ}

theorem marginals (h : x∈hull S) (e : E) : 0 ≤ x e ∧ x e ≤ 1 := by
  obtain ⟨p,w,rfl⟩ := h
  rw [line]
  exact ⟨sum_nonneg fun i _ => w.1 i,(sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun i _ _ => w.1 i)).trans w.2.le⟩

end
end MatchingEntropy
