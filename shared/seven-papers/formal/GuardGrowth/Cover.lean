import Width.CutCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Width.GuardGrowth

open scoped Matrix BigOperators Classical

open Set

variable {V S T A : Type*}

def Independent (Q : V → V → Prop) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ Q u v

def Clique (Q : V → V → Prop) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Q u v

section Weighted

variable [Fintype V]

noncomputable def independentSets (Q : V → V → Prop) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (Independent Q)

theorem mem_independentSets {Q : V → V → Prop} {I : Finset V} :
    I ∈ independentSets Q ↔ Independent Q I := by
  classical
  simp [independentSets]

theorem independentSets_nonempty (Q : V → V → Prop) : (independentSets Q).Nonempty :=
  ⟨∅, mem_independentSets.mpr (by simp [Independent])⟩

noncomputable def alpha (Q : V → V → Prop) (w : V → ℝ) : ℝ :=
  (independentSets Q).sup' (independentSets_nonempty Q) (fun I => ∑ v ∈ I, w v)

theorem independent_le_alpha {Q : V → V → Prop} (w : V → ℝ) {I : Finset V}
    (hi : Independent Q I) : ∑ v ∈ I, w v ≤ alpha Q w :=
  Finset.le_sup' (fun I : Finset V => ∑ v ∈ I, w v) (mem_independentSets.mpr hi)

theorem exists_alpha (Q : V → V → Prop) (w : V → ℝ) :
    ∃ I : Finset V, Independent Q I ∧ alpha Q w = ∑ v ∈ I, w v := by
  obtain ⟨I, hI, he⟩ := Finset.exists_mem_eq_sup' (independentSets_nonempty Q)
    (fun I => ∑ v ∈ I, w v)
  exact ⟨I, mem_independentSets.mp hI, he⟩

theorem alpha_nonneg (Q : V → V → Prop) (w : V → ℝ) : 0 ≤ alpha Q w := by
  simpa using independent_le_alpha (Q := Q) w (I := ∅) (by simp [Independent])

/-- State-level clique weights cover each state's full prefix multiplicity. -/
structure CliqueCover (Q : V → V → Prop) (w : V → ℝ) where
  weight : Finset V → ℝ
  nonneg : ∀ K, 0 ≤ weight K
  supported : ∀ K, weight K ≠ 0 → Clique Q K
  covers : ∀ v, w v ≤ ∑ K : Finset V, if v ∈ K then weight K else 0

noncomputable def CliqueCover.cost {Q : V → V → Prop} {w : V → ℝ}
    (C : CliqueCover Q w) : ℝ := ∑ K, C.weight K

theorem CliqueCover.cost_nonneg {Q : V → V → Prop} {w : V → ℝ}
    (C : CliqueCover Q w) : 0 ≤ C.cost := Finset.sum_nonneg (fun K _ => C.nonneg K)

noncomputable def indexedWeight {J : Type*} [Fintype J] (cl : J → Finset V)
    (x : J → ℝ) (K : Finset V) : ℝ := ∑ j, if cl j = K then x j else 0

theorem indexedWeight_sum {J : Type*} [Fintype J] (cl : J → Finset V) (x : J → ℝ) :
    ∑ K : Finset V, indexedWeight cl x K = ∑ j, x j := by
  simp only [indexedWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem indexedWeight_incidence {J : Type*} [Fintype J] (cl : J → Finset V) (x : J → ℝ)
    (v : V) :
    (∑ K : Finset V, if v ∈ K then indexedWeight cl x K else 0) =
      ∑ j, if v ∈ cl j then x j else 0 := by
  classical
  let F := (Finset.univ : Finset (Finset V)).filter (fun K => v ∈ K)
  rw [← Finset.sum_filter]
  change (∑ K ∈ F, ∑ j, if cl j = K then x j else 0) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [F]

noncomputable def CliqueCover.ofIndexed {J : Type*} [Fintype J] {Q : V → V → Prop}
    {w : V → ℝ} (cl : J → Finset V) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hcl : ∀ j, Clique Q (cl j)) (hcov : ∀ v, w v ≤ ∑ j, if v ∈ cl j then x j else 0) :
    CliqueCover Q w where
  weight := indexedWeight cl x
  nonneg K := Finset.sum_nonneg (fun j _ => by by_cases hj : cl j = K <;> simp [hj,hx])
  supported K hn := by
    by_contra hK
    apply hn
    exact Finset.sum_eq_zero (fun j _ => by
      have hj : cl j ≠ K := fun he => hK (he ▸ hcl j)
      simp [hj])
  covers v := by rw [indexedWeight_incidence]; exact hcov v

theorem CliqueCover.ofIndexed_cost {J : Type*} [Fintype J] {Q : V → V → Prop}
    {w : V → ℝ} (cl : J → Finset V) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hcl : ∀ j, Clique Q (cl j)) (hcov : ∀ v, w v ≤ ∑ j, if v ∈ cl j then x j else 0) :
    (CliqueCover.ofIndexed cl x hx hcl hcov).cost = ∑ j, x j := indexedWeight_sum cl x

theorem CliqueCover.sum_le {Q : V → V → Prop} {w : V → ℝ} (C : CliqueCover Q w)
    (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) {b : ℝ}
    (hclique : ∀ K, Clique Q K → ∑ v ∈ K, c v ≤ b) :
    ∑ v, w v * c v ≤ b * C.cost := by
  classical
  have he (K : Finset V) :
      ∑ v : V, (if v ∈ K then C.weight K else 0) * c v =
        C.weight K * ∑ v ∈ K, c v := by
    simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
    have hset : (Finset.univ.filter (· ∈ K)) = K := by ext; simp
    rw [hset]
  calc
    _ ≤ ∑ v, (∑ K : Finset V, if v ∈ K then C.weight K else 0) * c v :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (C.covers v) (hc v))
    _ = ∑ K, C.weight K * ∑ v ∈ K, c v := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun K _ => he K)
    _ ≤ ∑ K, C.weight K * b := by
      apply Finset.sum_le_sum
      intro K _
      by_cases he : C.weight K = 0
      · simp [he]
      · exact mul_le_mul_of_nonneg_left (hclique K (C.supported K he)) (C.nonneg K)
    _ = b * C.cost := by simp [CliqueCover.cost, Finset.mul_sum, mul_comm]

theorem alpha_le_theta {Q : V → V → Prop} (hq : ∀ u v, Q u v → u ≠ v)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) : alpha Q w ≤ weightedTheta Q w := by
  classical
  obtain ⟨I, hI, hval⟩ := exists_alpha Q w
  let h : Fin 1 → ℝ := 1
  let p (i : V) : Fin 1 → ℝ := if i ∈ I then h else 0
  let x (i : V) : ℝ := if i ∈ I then 1 else 0
  have hh : h ⬝ᵥ h = 1 := by simp [h,dotProduct]
  obtain ⟨h',v',hh',hu',ho',hx⟩ := normalized_projections Q h p x hq hh
    (fun i => by by_cases hi : i ∈ I <;> simp [p,x,hi,hh])
    (fun i => by by_cases hi : i ∈ I <;> simp [p,x,hi,hh])
    (fun i j he => by
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [p,hi,hj]
      exact (hI i hi j hj he).elim)
  have hle := le_csSup (thetaValues_bddAbove Q w hw)
    (thetaValues_of_witness Q w h' v' hh' hu' ho')
  have hid : (∑ i, w i * (h' ⬝ᵥ v' i)^2) = ∑ i ∈ I, w i := by
    simp only [hx, x]
    rw [show I = Finset.univ.filter (· ∈ I) by ext; simp, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by by_cases hi : i ∈ I <;> simp [hi])
  rwa [hid, ← hval] at hle

theorem theta_le_cover {Q : V → V → Prop} (hq : ∀ u v, Q u v → u ≠ v)
    {w : V → ℝ} (C : CliqueCover Q w) : weightedTheta Q w ≤ C.cost := by
  classical
  apply csSup_le (thetaValues_nonempty Q hq w)
  rintro a ⟨d,h,v,hh,hv,ho,rfl⟩
  simpa using C.sum_le (fun i => (h ⬝ᵥ v i)^2) (fun _ => sq_nonneg _) (b := 1)
    (fun K hK => by
      have hb := bessel (I := K) h (fun i => v i.val) (fun i => hv i.val)
        (fun i j hne => ho _ _ (hK i i.property j j.property (fun he => hne (Subtype.ext he))))
      rw [hh, ← Finset.sum_attach K] at *
      simpa only [Finset.univ_eq_attach] using hb)

theorem theta_eq_alpha_of_cover {Q : V → V → Prop} (hq : ∀ u v, Q u v → u ≠ v)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (C : CliqueCover Q w)
    (he : C.cost ≤ alpha Q w) : weightedTheta Q w = alpha Q w :=
  le_antisymm ((theta_le_cover hq C).trans he) (alpha_le_theta hq w hw)

end Weighted

def alphabetRelation (r : A → A → Prop) (a b : A) := a ≠ b ∧ r a b

noncomputable def alphabetAlpha [Fintype A] (r : A → A → Prop) : ℝ :=
  alpha (alphabetRelation r) (fun _ => 1)

/-- The combinatorial compatibility condition between two successive guards. -/
def Legal (Q : S → S → Prop) (Q' : T → T → Prop) (r : A → A → Prop)
    (out : S → Finset (T × A)) : Prop :=
  ∀ s t p q, p ∈ out s → q ∈ out t → (s ≠ t ∨ p ≠ q) →
    (s = t ∨ Q s t) → r p.2 q.2 → Q' p.1 q.1

private theorem clique_outgoing_bound [Fintype A]
    {Q : S → S → Prop} {Q' : T → T → Prop} {r : A → A → Prop}
    (hr : ∀ a, r a a) {out : S → Finset (T × A)} (hlegal : Legal Q Q' r out)
    {K : Finset S} (hK : Clique Q K) {I : Finset T} (hI : Independent Q' I) :
    (∑ s ∈ K, (((out s).filter fun p : T × A => p.1 ∈ I).card : ℝ)) ≤ alphabetAlpha r := by
  classical
  let U := K.sigma (fun s => (out s).filter (fun p => p.1 ∈ I))
  let f : Sigma (fun _ : S => T × A) → A := fun x => x.2.2
  have incompatible (x y : Sigma (fun _ : S => T × A)) (hx : x ∈ U) (hy : y ∈ U)
      (hne : x ≠ y) (hconf : r (f x) (f y)) : False := by
    have hx' := Finset.mem_sigma.mp hx
    have hy' := Finset.mem_sigma.mp hy
    obtain ⟨hxo, hxI⟩ := Finset.mem_filter.mp hx'.2
    obtain ⟨hyo, hyI⟩ := Finset.mem_filter.mp hy'.2
    have hcase : x.1 = y.1 ∨ Q x.1 y.1 := by
      by_cases he : x.1 = y.1
      · exact Or.inl he
      · exact Or.inr (hK x.1 hx'.1 y.1 hy'.1 he)
    have hdiff : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      rcases x with ⟨s,p⟩
      rcases y with ⟨t,q⟩
      by_contra! he
      obtain ⟨rfl,rfl⟩ := he
      exact hne rfl
    exact hI _ hxI _ hyI (hlegal _ _ _ _ hxo hyo hdiff hcase hconf)
  have hinj : Set.InjOn f U := by
    intro x hx y hy he
    by_contra hn
    exact incompatible x y hx hy hn (he ▸ hr (f x))
  have hset : Independent (alphabetRelation r) (U.image f) := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact incompatible x y hx hy (fun h => hab.1 (congrArg f h)) hab.2
  have hb := independent_le_alpha (fun _ => (1 : ℝ)) hset
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injOn hinj] at hb
  simpa [U, Finset.card_sigma, alphabetAlpha] using hb

theorem alpha_transfer_le_cover [Fintype S] [Fintype T] [Fintype A]
    {Q : S → S → Prop} {Q' : T → T → Prop} {r : A → A → Prop}
    (hr : ∀ a, r a a) {out : S → Finset (T × A)} (hlegal : Legal Q Q' r out)
    {w : S → ℝ} (C : CliqueCover Q w) :
    alpha Q' (transferredWeight out w) ≤ alphabetAlpha r * C.cost := by
  classical
  obtain ⟨I,hI,he⟩ := exists_alpha Q' (transferredWeight out w)
  let x (t : T) : ℝ := if t ∈ I then 1 else 0
  have hsum : (∑ t ∈ I, transferredWeight out w t) =
      ∑ s, w s * (((out s).filter fun p => p.1 ∈ I).card : ℝ) := by
    calc
      _ = ∑ t, transferredWeight out w t * x t := by
        rw [show I = Finset.univ.filter (· ∈ I) by ext; simp, Finset.sum_filter]
        exact Finset.sum_congr rfl (fun t _ => by by_cases ht : t ∈ I <;> simp [x,ht])
      _ = ∑ s, w s * ∑ p ∈ out s, x p.1 := weighted_sum_transfer out w x
      _ = _ := by simp [x, Finset.sum_boole]
  rw [he, hsum]
  exact C.sum_le _ (fun _ => Nat.cast_nonneg _)
    (fun K hK => clique_outgoing_bound hr hlegal hK hI)

end Width.GuardGrowth
