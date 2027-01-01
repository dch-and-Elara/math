import Wild.Grade
noncomputable section
namespace Wild.Grading
open MvPolynomial Module
variable {k G : Type*} [Field k] [AddCommGroup G]
set_option maxHeartbeats 900000

theorem infiniteBase (k G : Type*) [Field k] [AddCommGroup G] : Infinite (base k G) := by
  classical
  let z : base k G := ⟨_,symbol_deg k (0:G)⟩
  apply Infinite.of_injective (fun n : ℕ => z^n)
  intro m n h
  have hh : emb k G (X (0:G) ^ m) = emb k G (X (0:G) ^ n) := by
    rw [map_pow,map_pow]
    simpa [z,symbol] using congrArg Subtype.val h
  have he := inj hh
  rw [X_pow_eq_monomial, X_pow_eq_monomial] at he
  simpa using DFunLike.congr_fun (monomial_left_injective one_ne_zero he) (0:G)

variable [Fintype G]

theorem separate {p : G → P k G} (h : ∀ g, H (p g) g) (hs : ∑ g, p g = 0) (g : G) :
    p g = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases he : Finsupp.weight (fun x:G => x) d = g
  · have hh := congrArg (fun p : P k G => p.coeff d) hs
    change (∑ g, p g).coeff d = (0 : P k G).coeff d at hh
    rw [coeff_sum, Finset.sum_eq_single g] at hh
    · exact hh
    · intro a _ ha
      exact (h a).coeff_eq_zero d (he ▸ Ne.symm ha)
    · simp
  · rw [(h g).coeff_eq_zero d he]; simp

theorem independent (k G : Type*) [Field k] [AddCommGroup G] [Fintype G] :
    LinearIndependent (base k G) (symbol k : G → Q k G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  choose p b hp hb hn he using fun g => (show deg (a g : Q k G) 0 from (a g).property)
  let R g := ∏ j ∈ Finset.univ.erase g, b j
  let u := fun g => p g * R g * X g
  have hu (g) : H (u g) g := by
    have hR : H (R g) 0 := by
      simpa [R] using IsWeightedHomogeneous.prod (Finset.univ.erase g) b
        (fun _ => (0:G)) (fun j _ => hb j)
    simpa [u] using ((hp g).mul hR).mul (isWeightedHomogeneous_X k (fun x:G => x) g)
  let B := ∏ g, b g
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hn g
  have hm (g : G) : emb k G (u g) = (a g • symbol k g) * emb k G B := by
    have hbg : B = b g * R g := (Finset.mul_prod_erase _ b (Finset.mem_univ g)).symm
    change _ = ((a g : Q k G) * emb k G (X g)) * _
    simp only [u,hbg,map_mul,← he g]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hz : ∑ g, u g = 0 := inj (by rw [map_sum]; simp_rw [hm]; rw [← Finset.sum_mul,ha,zero_mul,map_zero])
  have hi := hm i
  rw [separate hu hz i, map_zero] at hi
  exact Subtype.ext ((mul_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_right
    (nz hB))).resolve_right (symbol_ne k _))

theorem spanAll (k G : Type*) [Field k] [AddCommGroup G] [Fintype G] :
    ⊤ ≤ Submodule.span (base k G) (Set.range (symbol k : G → Q k G)) := by
  classical
  let S := Submodule.span (base k G) (Set.range (symbol k : G → Q k G))
  have hdeg {x : Q k G} {g : G} (hx : deg x g) : x ∈ S := by
    obtain ⟨a,rfl⟩ := factor hx
    exact S.smul_mem a (Submodule.subset_span (Set.mem_range_self _))
  have hp (p : P k G) : emb k G p ∈ S := by
    rw [← sum_weightedHomogeneousComponent (fun x:G => x) p, finsum_eq_sum_of_fintype, map_sum]
    exact S.sum_mem fun g _ => hdeg (ofPoly (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  intro z _
  obtain ⟨p,b,hb,rfl⟩ := IsFractionRing.div_surjective (P k G) z
  let y := emb k G b
  have hy : y ≠ 0 := nz (nonZeroDivisors.ne_zero hb)
  have hm : ∀ x ∈ S, y * x ∈ S := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => y*x ∈ S) ?_ (by simp)
      (fun a b _ _ h1 h2 => by rw [mul_add]; exact S.add_mem h1 h2)
      (fun a b _ h => by rw [mul_smul_comm]; exact S.smul_mem a h) hx
    rintro _ ⟨g,rfl⟩
    exact map_mul (emb k G) b (X g) ▸ hp (b * X g)
  let m : S →ₗ[base k G] S :=
    { toFun := fun x => ⟨y * x.val,hm _ x.property⟩
      map_add' := fun x z => Subtype.ext (mul_add _ _ _)
      map_smul' := fun t x => Subtype.ext (mul_smul_comm _ _ _) }
  have hi : Function.Injective m := fun _ _ he =>
    Subtype.ext (mul_left_cancel₀ hy (congrArg Subtype.val he))
  let : Module.Finite (base k G) S := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨_,hp p⟩
  have he : (x:Q k G) = emb k G p / y := (eq_div_iff hy).mpr (by
    rw [mul_comm]; exact congrArg Subtype.val hx)
  exact he ▸ x.property

def basis (k G : Type*) [Field k] [AddCommGroup G] [Fintype G] :
    Basis G (base k G) (Q k G) := Basis.mk (independent k G) (spanAll k G)
end Wild.Grading
