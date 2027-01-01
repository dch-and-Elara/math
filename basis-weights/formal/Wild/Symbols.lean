import Wild.Det
import Weights.WeightedSpace
noncomputable section
namespace Wild
open Module Journal.Weights
variable {K L G E : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup G] [Fintype G]
  {r : ℕ}
set_option maxHeartbeats 900000

structure Labels (K L G : Type*) [Field K] [Field L] [Algebra K L] [AddCommGroup G] where
  u : Basis G K L
  add : ∀ g h, ∃ a : K, a ≠ 0 ∧ u g * u h = a • u (g+h)
  unit : ∃ a : K, a ≠ 0 ∧ (1:L) = a • u 0

namespace Labels
variable (b : Labels K L G)
def supported (S : Set G) := Submodule.span K (b.u '' S)

theorem dim (S : Set G) : finrank K (b.supported S) = S.ncard := by
  classical
  let := (Set.toFinite S).fintype
  have h := b.u.linearIndependent.comp (Subtype.val : S → G) Subtype.val_injective
  rw [supported, show b.u '' S = Set.range (b.u ∘ (Subtype.val : S → G)) by ext; simp, finrank_span_eq_card h, Set.ncard_eq_toFinset_card', Set.toFinset_card]

theorem prod {ι : Type*} (s : Finset ι) (w : ι → G) :
    ∃ a : K, a ≠ 0 ∧ ∏ i ∈ s, b.u (w i) = a • b.u (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using b.unit
  | insert i s hi ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨d,hd,h⟩ := b.add (w i) (∑ j ∈ s,w j)
    exact ⟨a*d,mul_ne_zero ha hd,by rw [Finset.prod_insert hi, Finset.sum_insert hi,he,
      mul_smul_comm,h,smul_smul]⟩

theorem stab {S : Set G} (hs : Aperiodic S) (c : L)
    (hc : ∀ g ∈ S, c * b.u g ∈ b.supported S) : ∃ a : K, algebraMap K L a = c := by
  classical
  let p := b.u.equivFun
  have hz (x : L) (hx : x ∈ b.supported S) (i : G) (hi : i ∉ S) : p x i = 0 := by
    refine Submodule.span_induction (p := fun x _ => p x i = 0) ?_ (by simp)
      (fun a b _ _ h h' => by simp [h,h']) (fun a b _ h => by simp [h]) hx
    rintro _ ⟨g,hg,rfl⟩
    exact (b.u.equivFun_self g i).trans (ite_eq_right (show g ≠ i from fun e => hi (e ▸ hg)))
  have hper (i : G) (hi : p c i ≠ 0) : i = 0 := by
    apply hs
    apply mem_periods_of_translate_subset (Set.toFinite S)
    intro t ht
    by_contra hn
    have h := hz _ (hc t ht) _ hn
    choose a ha he using fun g => b.add g t
    have he' : c * b.u t = ∑ g, (p c g * a g) • b.u (g+t) := by
      conv_lhs => rw [← b.u.sum_equivFun c, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by rw [smul_mul_assoc,he,smul_smul]
    rw [he', map_sum, Finset.sum_apply, Finset.sum_eq_single i] at h
    · simp [p, ha,add_comm t i] at h
      exact hi h
    · intro g _ hg
      simp [p, hg,add_comm t i]
    · simp
  have h0 : c = p c 0 • b.u 0 := by
    refine (b.u.sum_equivFun c).symm.trans ?_
    rw [Finset.sum_eq_single 0]
    · intro g _ hg
      have he : p c g = 0 := Classical.byContradiction fun e => hg (hper g e)
      change b.u.equivFun c g = 0 at he
      rw [he,zero_smul]
    · simp
  obtain ⟨a,ha,he⟩ := b.unit
  refine ⟨p c 0 / a,?_⟩
  rw [← mul_one (algebraMap K L _), ← Algebra.smul_def, he, smul_smul, div_mul_cancel₀ _ ha]
  exact h0.symm

end Labels
end Wild
