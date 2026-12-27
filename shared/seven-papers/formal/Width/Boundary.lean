import Width.RankGap

open Set Filter
open scoped Topology Classical

namespace Width

variable {A S : Type*}

/-- Boolean acceptance also permits sets of initial and terminal states. -/
def boundaryLanguage (E : Edges A S) (n : ℕ) (initial final : Set S) : Set (List A) :=
  {w | w.length = n ∧ ∃ s ∈ initial, ∃ t ∈ final, Reads E 0 s w t}

theorem boundaryLanguage_length (E : Edges A S) (n : ℕ) (initial final : Set S) :
    ∀ w ∈ boundaryLanguage E n initial final, w.length = n :=
  fun _ h => h.1

def BoundaryCutState (E : Edges A S) (n : ℕ) (initial final : Set S) (i : ℕ) :=
  {u : S // (∃ s ∈ initial, Reachable E s i u) ∧ (∃ t ∈ final, Productive E n t i u)}

noncomputable instance [Fintype S] (E : Edges A S) (n : ℕ) (initial final : Set S) (i : ℕ) :
    Fintype (BoundaryCutState E n initial final i) := by
  unfold BoundaryCutState
  infer_instance

theorem boundary_residual_width [Fintype A] [Fintype S] (E : Edges A S)
    (n : ℕ) (initial final : Set S) (i : ℕ) :
    Fintype.card
      (CutState (residualEdges A n) n
        (residualStart (boundaryLanguage E n initial final) (boundaryLanguage_length E n initial final))
        (residualFinish A n) i) ≤ 2 ^ Fintype.card (BoundaryCutState E n initial final i) := by
  apply residual_width_le_of_union (boundaryLanguage_length E n initial final)
    (fun v (u : BoundaryCutState E n initial final i) => ∃ s ∈ initial, Reads E 0 s v u.val)
    (fun u w => i+w.length=n ∧ ∃ t ∈ final, Reads E i u.val w t)
  intro v h w
  subst i
  constructor
  · rintro ⟨hlen,s,hs,t,ht,h⟩
    rw [List.length_append] at hlen
    obtain ⟨u,hv,hw⟩ := (reads_append v w 0 s t).mp h
    rw [Nat.zero_add] at hw
    exact ⟨⟨u,⟨s,hs,reads_reachable hv⟩,⟨t,ht,reads_productive hw hlen⟩⟩,
      ⟨s,hs,hv⟩,hlen,⟨t,ht,hw⟩⟩
  · rintro ⟨u,⟨s,hs,hv⟩,hlen,t,ht,hw⟩
    exact ⟨by simpa only [List.length_append] using hlen,s,hs,t,ht,
      (reads_append v w 0 s t).mpr ⟨u.val,hv,by simpa only [Nat.zero_add] using hw⟩⟩

/-- Boundary sets do not change the uniform positive-density rate bound. -/
theorem boundary_width_density_gap {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ δ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (hδ : 0 < δ) (W : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type*) [Fintype S] (E : Edges A S) (n : ℕ) (initial final : Set S),
      IndependentLanguage r (boundaryLanguage E n initial final) →
      δ*(n+1 : ℝ) ≤ (((Finset.range (n+1)).filter
        (fun i => Fintype.card (BoundaryCutState E n initial final i) ≤ W)).card : ℝ) →
      (Fintype.card (LanguageWord n (boundaryLanguage E n initial final)) : ℝ) ≤ C * R^n := by
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := bounded_residual_cut_gap ts Rep hr hτ hc hδ (2^W)
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro S _ E n initial final hI hd
  exact hgap n _ (boundaryLanguage_length E n initial final) hI _ (Finset.filter_subset _ _)
    (fun i hi => (boundary_residual_width E n initial final i).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Finset.mem_filter.mp hi).2)) hd

theorem boundary_narrow_cut_density_zero {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (W : ℕ)
    (S : ℕ → Type*) [∀ j, Fintype (S j)] (E : ∀ j, Edges A (S j))
    (n : ℕ → ℕ) (initial final : ∀ j, Set (S j))
    (hI : ∀ j, IndependentLanguage r (boundaryLanguage (E j) (n j) (initial j) (final j)))
    (hn : Tendsto n atTop atTop)
    (hRate : Tendsto (fun j =>
      (Fintype.card (LanguageWord (n j) (boundaryLanguage (E j) (n j) (initial j) (final j))) : ℝ)
        ^ ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto (fun j => (((Finset.range (n j+1)).filter
      (fun i => Fintype.card (BoundaryCutState (E j) (n j) (initial j) (final j) i) ≤ W)).card : ℝ) /
        (n j+1)) atTop (𝓝 0) := by
  refine residual_bounded_cuts_density_zero ts Rep hr hτ hc n
    (fun j => boundaryLanguage (E j) (n j) (initial j) (final j))
    (fun j => boundaryLanguage_length (E j) (n j) (initial j) (final j)) hI
    (fun j i => Fintype.card (BoundaryCutState (E j) (n j) (initial j) (final j) i) ≤ W)
    (2^W) (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)) ?_ hn hRate
  exact fun j i hi => (boundary_residual_width (E j) (n j) (initial j) (final j) i).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi)

#print axioms boundary_residual_width
#print axioms boundary_width_density_gap
#print axioms boundary_narrow_cut_density_zero

end Width
