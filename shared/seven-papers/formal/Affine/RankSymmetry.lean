import Affine.Ferrers

open Finset Matrix Relation

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {I K : Type*} [Fintype I] [DecidableEq I] [LinearOrder I] [Fintype K] [Field K]

noncomputable def supportBits (A : Matrix I I K) : Matrix I I Bit := by
  classical
  exact fun i j => if A i j = 0 then 0 else 1

@[simp] theorem supportBits_one (A : Matrix I I K) (i j : I) :
    supportBits A i j = 1 ↔ A i j ≠ 0 := by
  classical
  by_cases h : A i j = 0 <;> simp [supportBits,h]

noncomputable def rankList (O : LinearOrder K) : Fin (Fintype.card K) ≃ K :=
  (@Fintype.orderIsoFinOfCardEq K O _ _ rfl).toEquiv

theorem rankList_mono (O : LinearOrder K) {u v : Fin (Fintype.card K)} (h : u ≤ v) :
    @LE.le K O.toLE (rankList O u) (rankList O v) :=
  (@Fintype.orderIsoFinOfCardEq K O _ _ rfl).monotone h

noncomputable def unrank (ord : I → LinearOrder K) (x : I → Fin (Fintype.card K)) (i : I) :=
  rankList (ord i) (x i)

theorem unrank_update (ord : I → LinearOrder K) (x : I → Fin (Fintype.card K)) (i : I) (a) :
    unrank ord (Function.update x i a) = Function.update (unrank ord x) i (rankList (ord i) a) := by
  funext k
  by_cases h : k = i <;> simp [unrank,h]

theorem row_injective (A : Matrix I I K) (b : I → K) (x : I → K)
    (i j : I) (h : A i j ≠ 0) :
    Function.Injective (fun t => affineMap A b (Function.update x j t) i) := by
  intro t u he
  have hz : (A *ᵥ (Function.update x j t - Function.update x j u)) i = 0 := by
    rw [mulVec_sub, Pi.sub_apply]
    exact sub_eq_zero.mpr (add_right_cancel (b := b i) he)
  have he' : Function.update x j t - Function.update x j u = Pi.single j (t-u) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [he', Matrix.mulVec_single] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h)

private theorem allowed_alignment (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (ord : I → LinearOrder K) (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates ord f) (he : firstLevel g = firstLevel f)
    {r i : I} (hi : Allowed (supportBits A) r i)
    (x y : I → K) (hrest : ∀ j, j ≠ i → x j = y j)
    (hobs : @LE.le _ (observedOrder g r).toLE (affineMap A b x r) (affineMap A b y r)) :
    f x ≤ f y := by
  obtain ⟨e,hE,rfl⟩ := hi
  exact matched_row_alignment A b hA ord f g hfg hf he e
    (fun k => (supportBits_one _ _ _).mp (hE k)) r x y hrest hobs

theorem pivot_ranks (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (ord : I → LinearOrder K) (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates ord f) (he : firstLevel g = firstLevel f)
    {r i : I} (hi : Allowed (supportBits A) r i)
    (x : I → Fin (Fintype.card K)) :
    ∃ p : Equiv.Perm (Fin (Fintype.card K)),
      (∀ t, p t = (rankList (observedOrder g r)).symm
        (affineMap A b (unrank ord (Function.update x i t)) r)) ∧
      (Monotone fun t => f (unrank ord (Function.update x i t))) ∧
      (Monotone fun t => f (unrank ord (Function.update x i (p.symm t)))) := by
  have hri : A r i ≠ 0 := by
    obtain ⟨e,hE,rfl⟩ := hi
    exact (supportBits_one _ _ _).mp (hE r)
  let σ := rankList (observedOrder g r)
  let F (t : Fin (Fintype.card K)) := unrank ord (Function.update x i t)
  let q (t : Fin (Fintype.card K)) := σ.symm (affineMap A b (F t) r)
  have hinj : Function.Injective q := by
    intro t u h
    apply (rankList (ord i)).injective
    apply row_injective A b (unrank ord x) r i hri
    simpa only [F,unrank_update] using σ.symm.injective h
  let p := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hinj)
  refine ⟨p,fun _ => rfl,?_,?_⟩
  · intro u v huv
    simp only [unrank_update]
    exact hf i _ (rankList_mono (ord i) huv)
  · intro u v huv
    apply allowed_alignment A b hA ord f g hfg hf he hi
    · intro j hj
      simp only [unrank,Function.update_of_ne hj]
    · have hp (a) : affineMap A b (F (p.symm a)) r = σ a := by
        apply σ.symm.injective
        rw [Equiv.symm_apply_apply]
        exact p.apply_symm_apply a
      change @LE.le _ (observedOrder g r).toLE (affineMap A b (F (p.symm u)) r)
        (affineMap A b (F (p.symm v)) r)
      rw [hp,hp]
      exact rankList_mono _ huv

/-- Saturated pivots in one actual affine row give a transposition on the native rank cube. -/
theorem rank_swap_allowed (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (ord : I → LinearOrder K) (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates ord f) (he : firstLevel g = firstLevel f)
    {r i j : I} (hi : Allowed (supportBits A) r i) (hj : Allowed (supportBits A) r j)
    (x : I → Fin (Fintype.card K)) :
    f (unrank ord (x ∘ Equiv.swap i j)) = f (unrank ord x) := by
  by_cases h : i = j
  · subst j; simp
  let y (u v : Fin (Fintype.card K)) := Function.update (Function.update x j v) i u
  have hy (u v) : y u v = Function.update (Function.update x i u) j v :=
    (Function.update_comm h _ _ _).symm
  choose R hR mR mR' using fun v =>
    pivot_ranks A b hA ord f g hfg hf he hi (Function.update x j v)
  choose C hC mC mC' using fun u =>
    pivot_ranks A b hA ord f g hfg hf he hj (Function.update x i u)
  let F (u v) := f (unrank ord (y u v))
  have hc (u) : F u = fun v => f (unrank ord (Function.update (Function.update x i u) j v)) := by
    funext v
    simp only [F,hy]
  have hobs (u v) : R v u = C u v := by
    rw [hR,hC, ← hy]
  have hsym (t : ℝ) :
      (if t ≤ F (x j) (x i) then (1 : ℝ) else 0) = if t ≤ F (x i) (x j) then 1 else 0 := by
    let H (a : ℝ) := if t ≤ a then (1 : ℝ) else 0
    have hH : Monotone H := by
      intro a b hab
      by_cases ht : t ≤ a
      · simp [H,ht,ht.trans hab]
      · simp [H,ht]; split <;> norm_num
    apply two_pivot_ferrers_symmetry (fun u v => H (F u v)) _ _ _ R C hobs _ _ (x j) (x i)
    · intro u v; unfold H; split <;> simp
    · exact fun v => hH.comp (mR v)
    · intro u; rw [hc]; exact hH.comp (mC u)
    · exact fun v => hH.comp (mR' v)
    · intro u; rw [hc]; exact hH.comp (mC' u)
  have h₁ : F (x j) (x i) ≤ F (x i) (x j) := by
    by_contra hlt
    simpa [hlt] using hsym (F (x j) (x i))
  have h₂ : F (x i) (x j) ≤ F (x j) (x i) := by
    by_contra hlt
    simpa [hlt] using hsym (F (x i) (x j))
  have hswap : x ∘ Equiv.swap i j = y (x j) (x i) := by
    funext k
    by_cases hi : k = i
    · simp [hi,y]
    by_cases hj : k = j
    · simp [hj,y,Ne.symm h]
    simp [y, Equiv.swap_apply_of_ne_of_ne, hi,hj]
  have hxx : y (x i) (x j) = x := by simp [y]
  rw [hswap]
  simpa only [F,hxx] using le_antisymm h₁ h₂

def RankInvariant {α : Type*} (F : (I → α) → ℝ) (i j : I) : Prop :=
  ∀ x : I → α, F (x ∘ Equiv.swap i j) = F x

private theorem rankInvariant_trans {α : Type*} {F : (I → α) → ℝ} {i j k : I}
    (h : RankInvariant F i j) (h' : RankInvariant F j k) : RankInvariant F i k := by
  by_cases hij : i = j
  · subst j; exact h'
  by_cases hjk : j = k
  · subst k; exact h
  by_cases hik : i = k
  · subst k; exact fun x => by simp
  have hji : j ≠ i := Ne.symm hij
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  intro x
  have he : x ∘ Equiv.swap i k =
      ((x ∘ Equiv.swap i j) ∘ Equiv.swap j k) ∘ Equiv.swap i j := by
    funext l
    by_cases li : l = i
    · subst l; simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    by_cases lj : l = j
    · subst l; simp [Equiv.swap_apply_of_ne_of_ne hji hjk,Equiv.swap_apply_of_ne_of_ne hij hik]
    by_cases lk : l = k
    · subst l; simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    simp [Equiv.swap_apply_of_ne_of_ne, li, lj, lk]
  rw [he, h, h', h]

/-- Swap symmetry across the entire strongly connected component after diagonal matching. -/
theorem component_rank_symmetry (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (ord : I → LinearOrder K) (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates ord f) (he : firstLevel g = firstLevel f)
    (hd : ∀ i, A i i ≠ 0) {a i j : I}
    (hi : i ∈ Affine.component (supportBits A) a) (hj : j ∈ Affine.component (supportBits A) a) :
    RankInvariant (f ∘ unrank ord) i j := by
  let M := supportBits A
  have hD (k : I) : M k k = 1 := (supportBits_one _ _ _).mpr (hd k)
  have aux {s t : I} (p : Reaches M s t) :
      Reaches M t s → RankInvariant (f ∘ unrank ord) s t := by
    induction p with
    | refl => exact fun _ _ => by simp
    | @tail k l path e ih =>
      intro hls
      have hkl : Reaches M k l := ReflTransGen.single (r := fun i j => M i j = 1) e
      exact rankInvariant_trans (ih (hkl.trans hls))
        (rank_swap_allowed A b hA ord f g hfg hf he (diag_allowed M hD k)
          (internal_allowed M hD e (hls.trans path)))
  obtain ⟨hai,hia⟩ := (mem_component _ _ _).mp hi
  obtain ⟨haj,hja⟩ := (mem_component _ _ _).mp hj
  exact aux (hia.trans haj) (hja.trans hai)

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.rank_swap_allowed
#print axioms Affine.FiniteAlphabet.component_rank_symmetry
