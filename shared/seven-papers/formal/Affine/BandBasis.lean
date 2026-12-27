import Affine.BandSplit
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def place (e : κ ↪ ι) : Cube κ →ₗ[Bit] Cube ι where
  toFun x := ∑ j, x j • axis (e j)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,mul_smul]

lemma at_place (e : κ ↪ ι) (x : Cube κ) (j : κ) : place e x (e j) = x j := by
  simp [place, Finset.sum_apply, axis, Pi.single_apply, e.injective.eq_iff]

lemma place_inj (e : κ ↪ ι) : Function.Injective (place e) := by
  intro x y h
  ext j
  rw [← at_place e x j,h,at_place]

lemma sites_place (e : κ ↪ ι) (x : Cube κ) : sites (place e x) = (sites x).map e := by
  ext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    simp [at_place]
  · push Not at hi
    simp [place,Finset.sum_apply,axis,fun j => Ne.symm (hi j),hi]

lemma straighten (F : Cube κ →ₗ[Bit] Cube ι) (hF : Function.Injective F) :
    ∃ (T : Change ι) (K : Finset ι), K.card = Fintype.card κ ∧
      ∀ x, wt (T (F x)) = wt x ∧ sites (T (F x)) ⊆ K := by
  have hc := Fintype.card_le_of_injective F hF
  simp only [Cube,Fintype.card_fun,ZMod.card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc)
  let L := (LinearEquiv.ofInjective F hF).symm.trans
    (LinearEquiv.ofInjective _ (place_inj e))
  obtain ⟨T,hT⟩ := Submodule.exists_linearEquiv_restrict_eq L
  refine ⟨T,univ.map e,by simp,fun x => ?_⟩
  have h : T (F x) = place e x := by
    simpa [L] using (hT (LinearEquiv.ofInjective F hF x)).symm
  rw [h,wt,sites_place,card_map]
  exact ⟨rfl,map_subset_map.mpr (subset_univ _)⟩

def raw (J : Finset ι) : Cube J →ₗ[Bit] Cube ι := place (Function.Embedding.subtype _)

lemma raw_sub (J : Finset ι) (x : Cube J) : sites (raw J x) ⊆ J := by
  rw [raw,sites_place]
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.property

lemma raw_restrict {J : Finset ι} {u : Cube ι} (h : sites u ⊆ J) :
    raw J (fun j => u j) = u := by
  funext i
  by_cases hi : i ∈ J
  · exact at_place (Function.Embedding.subtype (· ∈ J)) (fun j => u j) ⟨i,hi⟩
  have he (v : Cube ι) (h' : sites v ⊆ J) : v i = 0 := by
    by_contra hn
    exact hi (h' (mem_sites.mpr hn))
  rw [he _ (raw_sub J _), he _ h]

def joined (p : Cube κ →ₗ[Bit] Cube ι) (J : Finset ι) : Cube (κ ⊕ J) →ₗ[Bit] Cube ι where
  toFun x := p (fun j => x (.inl j)) + raw J (fun i => x (.inr i))
  map_add' x y := by
    change p ((fun j => x (.inl j)) + fun j => y (.inl j)) +
      raw J ((fun i => x (.inr i)) + fun i => y (.inr i)) = _
    rw [map_add,map_add,add_add_add_comm]
  map_smul' c x := by
    change p (c • fun j => x (.inl j)) + raw J (c • fun i => x (.inr i)) = _
    rw [map_smul,map_smul,← smul_add]; rfl

lemma joined_inj {p : Cube κ →ₗ[Bit] Cube ι} {J : Finset ι} (hp : Separated p J.card) :
    Function.Injective (joined p J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let a := fun j => x (Sum.inl j)
  let b := fun i => x (Sum.inr i)
  have he : p a = raw J b := (add_zero_iff _ _).mp hx
  have ha : a = 0 := by
    by_contra h
    exact (hp a h).not_ge (by rw [he]; exact card_le_card (raw_sub _ _))
  have hb : b = 0 := place_inj (Function.Embedding.subtype (· ∈ J))
    (show raw J b = raw J 0 by rw [← he,ha,map_zero,map_zero])
  funext i
  cases i with
  | inl j => exact congrFun ha j
  | inr j => exact congrFun hb j

lemma wt_pack (a : Cube κ) (b : Cube ι) :
    wt (Sum.elim a b) = wt a + wt b := by
  simp only [wt,sites,card_filter,Fintype.sum_sum_type]
  rfl

theorem boolean_upper {k : ℕ} {p : Cube κ →ₗ[Bit] Cube ι} {f : Cube ι → ℝ}
    (hp : Separated p (max (4*k) (budget (Fintype.card κ) k)))
    (hb : InBands p k f) (hf : Boolean f) :
    ∃ (A : Matrix ι ι Bit) (K : Finset ι), A.det ≠ 0 ∧
      DegreeLE (f ∘ affine A 0) (k + Fintype.card κ) ∧
      Uses (f ∘ affine A 0) K ∧ K.card ≤ budget (Fintype.card κ) k + Fintype.card κ := by
  obtain ⟨J,hJ,h⟩ := split_junta hf (fun a ha => (lt_of_le_of_lt (le_max_left _ _) (hp a ha))) hb
  have hs : Separated p J.card :=
    fun a ha => lt_of_le_of_lt (hJ.trans (le_max_right _ _)) (hp a ha)
  obtain ⟨T,K,hK,hT⟩ := straighten _ (joined_inj hs)
  have he (u : Cube ι) (hu : ft f u ≠ 0) :
      wt (T u) ≤ k + Fintype.card κ ∧ sites (T u) ⊆ K := by
    obtain ⟨a,ha,hj⟩ := h u hu
    let b : Cube J := fun j => (u+p a) j
    have hr : raw J b = u+p a := raw_restrict hj
    have hw : wt b ≤ k := by rw [← hr,raw,wt,sites_place,card_map] at ha; exact ha
    have he : joined p J (Sum.elim a b) = u := by
      change p a + raw J b = u
      rw [hr,add_comm, cancel_pair]
    have ht := hT (Sum.elim a b)
    rw [he,wt_pack] at ht
    exact ⟨ht.1.le.trans (by rw [add_comm]; exact Nat.add_le_add hw (wt_le _)),ht.2⟩
  obtain ⟨A,hA,hd,hu⟩ := compress T he
  refine ⟨A,K,hA,hd,hu,?_⟩
  simpa [hK, add_comm] using Nat.add_le_add_left hJ (Fintype.card κ)

#print axioms boolean_upper

end
end Affine.Band
