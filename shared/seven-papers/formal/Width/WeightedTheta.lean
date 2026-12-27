import Width.Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Matrix BigOperators
open Set

namespace Width

variable {S T A : Type*}

def thetaValues {V : Type*} [Fintype V] (Q : V → V → Prop) (weight : V → ℝ) : Set ℝ :=
  {a | ∃ (d : ℕ) (h : Fin d → ℝ) (v : V → Fin d → ℝ),
    h ⬝ᵥ h = 1 ∧ (∀ i, v i ⬝ᵥ v i = 1) ∧
    (∀ i j, Q i j → v i ⬝ᵥ v j = 0) ∧ a = ∑ i, weight i * (h ⬝ᵥ v i)^2}

noncomputable def weightedTheta {V : Type*} [Fintype V] (Q : V → V → Prop)
    (weight : V → ℝ) : ℝ := sSup (thetaValues Q weight)

theorem thetaValues_of_witness {V D : Type*} [Fintype V] [Fintype D]
    (Q : V → V → Prop) (weight : V → ℝ) (h : D → ℝ) (v : V → D → ℝ)
    (hh : h ⬝ᵥ h = 1) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i j, Q i j → v i ⬝ᵥ v j = 0) :
    (∑ i, weight i * (h ⬝ᵥ v i)^2) ∈ thetaValues Q weight := by
  classical
  let f := (Fintype.equivFin D).symm
  have hdot (u w : D → ℝ) : (u ∘ f) ⬝ᵥ (w ∘ f) = u ⬝ᵥ w := by
    exact Equiv.sum_comp f (fun x => u x * w x)
  exact ⟨_, h ∘ f, fun i => v i ∘ f, by simpa only [hdot] using hh,
    fun i => by simpa only [hdot] using hv i,
    fun i j hij => by simpa only [hdot] using ho i j hij,
    by simp only [hdot]⟩

theorem thetaValues_nonempty {V : Type*} [Fintype V] (Q : V → V → Prop)
    (hq : ∀ i j, Q i j → i ≠ j) (weight : V → ℝ) :
    (thetaValues Q weight).Nonempty := by
  let h : Fin 1 → ℝ := 1
  have hh : h ⬝ᵥ h = 1 := by simp [h, dotProduct]
  obtain ⟨h',v',hh',hu',ho',_⟩ :=
    normalized_projections Q h 0 0 hq hh (by simp) (by simp) (by simp)
  exact ⟨_, thetaValues_of_witness Q weight h' v' hh' hu' ho'⟩

theorem thetaValues_bddAbove {V : Type*} [Fintype V] (Q : V → V → Prop)
    (weight : V → ℝ) (hw : ∀ i, 0 ≤ weight i) : BddAbove (thetaValues Q weight) := by
  refine ⟨∑ i, weight i, ?_⟩
  rintro a ⟨d,h,v,hh,hv,_,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  have hb := bessel (I := Unit) h (fun _ => v i) (fun _ => hv i)
    (fun u v hne => (hne (Subsingleton.elim _ _)).elim)
  have hb' : (h ⬝ᵥ v i)^2 ≤ 1 := by simpa [hh] using hb
  simpa using mul_le_mul_of_nonneg_left hb' (hw i)

noncomputable def transferredWeight {S T A : Type*} [Fintype S]
    (out : S → Finset (T × A)) (w : S → ℝ) (t : T) : ℝ := by
  classical
  exact ∑ s, w s * ((out s).filter (fun p => p.1 = t)).card

theorem weighted_sum_transfer [Fintype S] [Fintype T]
    (out : S → Finset (T × A)) (w : S → ℝ) (x : T → ℝ) :
    ∑ t, transferredWeight out w t * x t = ∑ s, w s * ∑ p ∈ out s, x p.1 := by
  classical
  simp only [transferredWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := Prod.fst)
    (f := fun p : T × A => x p.1) (fun _ _ => Finset.mem_univ _) ]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∑ _p ∈ (out s).filter (fun p => p.1 = t), x t := by
      simp
    _ = _ := Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])

theorem weighted_theta_contraction [Fintype S] [Fintype T] {H : Type*} [Fintype H]
    (Q : S → S → Prop) (Q' : T → T → Prop) (r : A → A → Prop)
    (out : S → Finset (T × A)) {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ)
    (hq : ∀ s t, Q s t → s ≠ t) (hq' : ∀ s t, Q' s t → s ≠ t)
    (hlegal : ∀ s t p q, p ∈ out s → q ∈ out t → (s ≠ t ∨ p ≠ q) →
      (s = t ∨ Q s t) → r p.2 q.2 → Q' p.1 q.1)
    (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) :
    weightedTheta Q' (transferredWeight out w) ≤ τ * weightedTheta Q w := by
  apply csSup_le (thetaValues_nonempty Q' hq' _)
  rintro a ⟨d,h,v,hh,hv,ho,rfl⟩
  obtain ⟨h',v',hh',hv',ho',ha⟩ := theta_witness_push Q Q' r out Rep hq hlegal h v hh hv ho
  have hbound := le_csSup (thetaValues_bddAbove Q w hw)
    (thetaValues_of_witness Q w h' v' hh' hv' ho')
  have hscale : (∑ s, w s * (h' ⬝ᵥ v' s)^2) =
      τ⁻¹ * ∑ s, w s * ∑ p ∈ out s, (h ⬝ᵥ v p.1)^2 := by
    simp [ha, Finset.mul_sum, mul_left_comm]
  rw [weighted_sum_transfer out w (fun t => (h ⬝ᵥ v t)^2)]
  rw [hscale] at hbound
  exact (inv_mul_le_iff₀ hτ).mp hbound



/-- Extend the guard by isolated vertices for inactive state names. -/
def activeGuard (r : A → A → Prop) (E : Edges A S) (n i : ℕ) (s t : S) (u v : S) : Prop :=
  Active E n s t i u ∧ Active E n s t i v ∧ Guard r E s i u v

noncomputable def activeOutgoing [Fintype A] [Fintype S] (E : Edges A S)
    (n i : ℕ) (s t u : S) : Finset (S × A) := by
  classical
  exact Finset.univ.filter (fun p =>
    Active E n s t i u ∧ Active E n s t (i+1) p.1 ∧ E i u p.2 p.1)

/-- One transition of an ordinary unambiguous code contracts weighted theta
    by the certified alphabet rate. -/
theorem code_weighted_theta_contraction [Fintype A] [Fintype S] {H : Type*} [Fintype H]
    {r : A → A → Prop} {E : Edges A S} {n i : ℕ} {s t : S} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ) (hr : ∀ a, r a a)
    (C : Code r E n s t) (w : S → ℝ) (hw : ∀ j, 0 ≤ w j) :
    weightedTheta (activeGuard r E n (i+1) s t)
        (transferredWeight (activeOutgoing E n i s t) w) ≤
      τ * weightedTheta (activeGuard r E n i s t) w := by
  apply weighted_theta_contraction _ _ _ _ Rep hτ _ _ _ w hw
  · rintro u v ⟨hu,hv,hg⟩ rfl
    exact guard_no_loop C hr hu.2 hg
  · rintro u v ⟨hu,hv,hg⟩ rfl
    exact guard_no_loop C hr hu.2 hg
  · intro u v p q hp hq hdiff hconf hab
    obtain ⟨hu, hp', h₁⟩ : Active E n s t i u ∧ Active E n s t (i+1) p.1 ∧ E i u p.2 p.1 := by
      simpa [activeOutgoing] using hp
    obtain ⟨hv, hq', h₂⟩ : Active E n s t i v ∧ Active E n s t (i+1) q.1 ∧ E i v q.2 q.1 := by
      simpa [activeOutgoing] using hq
    refine ⟨hp', hq', guard_step hr hu.1 (hconf.imp_right (fun h => h.2.2)) h₁ h₂ hab ?_⟩
    intro he
    have hst := (Prod.mk.inj he).1
    have hap := (Prod.mk.inj (Prod.mk.inj he).2).1
    have hdest := (Prod.mk.inj (Prod.mk.inj he).2).2
    exact hdiff.elim (fun h => h hst) (fun h => h (Prod.ext hdest hap))

end Width
