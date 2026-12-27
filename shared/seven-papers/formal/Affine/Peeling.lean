import Affine.Blocks

open scoped BigOperators
open Finset Matrix Relation

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem agreeOutside_trans {S : Finset ι} {x y z : Cube ι}
    (hxy : AgreeOutside S x y) (hyz : AgreeOutside S y z) : AgreeOutside S x z :=
  fun i hi => (hxy i hi).trans (hyz i hi)

theorem agrees_after_flip (x : Cube ι) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    AgreeOutside S (x + axis i) x := by
  intro j hj
  have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp [hji]

theorem constant_on_face (F : Cube ι → Bool) (S : Finset ι) (x y : Cube ι)
    (hxy : AgreeOutside S x y)
    (hedge : ∀ z, AgreeOutside S z x → ∀ i ∈ S, F z = F (z + axis i)) :
    F x = F y := by
  induction S using Finset.induction_on generalizing x y with
  | empty =>
    have : x = y := funext fun i => hxy i (notMem_empty i)
    rw [this]
  | @insert i S hi ih =>
    let z : Cube ι := replace {i} x y
    have hz : AgreeOutside (insert i S) z x := by
      intro j hj
      have hji : j ≠ i := by simpa using fun e => hj (mem_insert.mpr (Or.inl e))
      simp [z, hji]
    have he : F x = F z := by
      by_cases h : x i = y i
      · have hxz : x = z := by
          funext j
          by_cases hj : j = i
          · subst j; simpa [z] using h
          · simp [z, hj]
        rw [hxz]
      · have hxz : x + axis i = z := by
          funext j
          by_cases hj : j = i
          · subst j
            rcases bit_cases (x i) with e | e <;> rcases bit_cases (y i) with e' | e' <;>
              simp_all [z, show (1 : Bit) + 1 = 0 by decide]
          · simp [z, hj]
        rw [← hxz]
        exact hedge x (fun _ _ => rfl) i (mem_insert_self _ _)
    have hzy : AgreeOutside S z y := by
      intro j hj
      by_cases h : j = i
      · subst j; simp [z]
      · simpa [z, h] using hxy j (fun e => (mem_insert.mp e).elim h hj)
    exact he.trans (ih z y hzy (fun w hw j hj =>
      hedge w (fun k hk => (hw k (fun hm => hk (mem_insert_of_mem hm))).trans (hz k hk))
        j (mem_insert_of_mem hj)))

def Mixed (B : Finset ι) (x : Cube ι) : Prop :=
  ∃ i ∈ B, ∃ j ∈ B, x i = 1 ∧ x j = 0

theorem not_mixed_homogeneous {B : Finset ι} {x : Cube ι} (h : ¬ Mixed B x) :
    ∃ c : Bit, ∀ i ∈ B, x i = c := by
  by_cases h0 : ∃ i ∈ B, x i = 0
  · obtain ⟨i, hi, hx⟩ := h0
    exact ⟨0, fun j hj => (bit_cases _).resolve_right (fun e => h ⟨j, hj, i, hi, e, hx⟩)⟩
  · exact ⟨1, fun j hj => (bit_cases _).resolve_left (fun e => h0 ⟨j, hj, e⟩)⟩

theorem mixed_flip {B : Finset ι} {x : Cube ι} {c : Bit} (h : ∀ i ∈ B, x i = c)
    {i j : ι} (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j) : Mixed B (x + axis i) := by
  rcases bit_cases c with rfl | rfl
  · exact ⟨i, hi, j, hj, by simp [h i hi], by simp [h j hj, Ne.symm hij]⟩
  · exact ⟨j, hj, i, hi, by simp [h j hj, Ne.symm hij],
      by simp [h i hi, show (1 : Bit) + 1 = 0 by decide]⟩

theorem mixed_values_equal (F : Cube ι → Bool) {B : Finset ι}
    (hsym : ∀ i ∈ B, ∀ j ∈ B, SwapInvariant F i j)
    (hcontext : ∀ i ∈ B, ∀ x, F x ≠ F (x + axis i) →
      ∀ j ∈ B, ∀ k ∈ B, j ≠ i → k ≠ i → x j = x k)
    {x y : Cube ι} (hxy : AgreeOutside B x y) (hx : Mixed B x) (hy : Mixed B y) :
    F x = F y := by
  let lo := replace B x 0
  have lower (v : Cube ι) (hv : AgreeOutside B v x) {i j : ι}
      (hi : i ∈ B) (hj : j ∈ B) (vi : v i = 1) (vj : v j = 0) :
      F v = F (lo + axis i) := by
    have hji : j ≠ i := fun e => by
      subst j
      rw [vi] at vj
      contradiction
    let C := (B.erase i).erase j
    apply constant_on_face F C v (lo + axis i)
    · intro k hk
      by_cases hki : k = i
      · subst k; simpa [lo, hi] using vi
      by_cases hkj : k = j
      · subst k; simpa [lo, hj, hji] using vj
      have hkB : k ∉ B := fun e => hk (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, e⟩⟩)
      simpa [lo, hkB, hki] using hv k hkB
    · intro z hz p hp
      obtain ⟨hpj, hpi, hpB⟩ := mem_erase.mp hp |>.imp_right mem_erase.mp
      by_contra h
      have heq := hcontext p hpB z h i hi j hj (Ne.symm hpi) (Ne.symm hpj)
      rw [hz i (by simp [C]), hz j (by simp [C]), vi, vj] at heq
      contradiction
  obtain ⟨i, hi, j, hj, xi, xj⟩ := hx
  obtain ⟨k, hk, l, hl, yk, yl⟩ := hy
  rw [lower x (fun _ _ => rfl) hi hj xi xj,
    lower y (fun p hp => (hxy p hp).symm) hk hl yk yl]
  have he : (lo + axis i) ∘ Equiv.swap i k = lo + axis k := by
    funext p
    have hlo : lo i = lo k := by simp [lo, hi, hk]
    have hp := congrFun (swap_same_bits lo hlo) p
    change lo (Equiv.swap i k p) + axis i (Equiv.swap i k p) = lo p + axis k p
    change lo (Equiv.swap i k p) = lo p at hp
    rw [hp]
    by_cases hpk : p = k
    · subst p; simp
    · have hn : Equiv.swap i k p ≠ i := fun h =>
        hpk ((Equiv.swap i k).injective (h.trans (Equiv.swap_apply_right i k).symm))
      simp [hpk, hn]
  rw [← he, hsym i hi k hk]

theorem block_replace_preserves (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (hd : ∀ i, A i i = 1) (F : Cube ι → Bool) (hF : IsIncreasingBool F)
    (hal : AlignedBool A b F) {S : Finset ι} (hS : ClosedRows A S) {a : ι}
    (ha : a ∈ S) (hR : ClosedRows A (S \ component A a)) (x : Cube ι) :
    F (replace (component A a) x (affine A b x)) = F x := by
  let B := component A a
  let z := replace B x (affine A b x)
  have haB : a ∈ B := (mem_component A a a).mpr ⟨.refl, .refl⟩
  have hzx : AgreeOutside B z x := fun i hi => replace_notMem hi _ _
  change F z = F x
  by_cases hbig : ∃ j ∈ B, j ≠ a
  · obtain ⟨p, hp, r, hr, hrp, hpr, s, hs, hsp, hps⟩ := block_mixed_row A b hA hd hS ha hR hbig
    obtain ⟨q, hq, hqa⟩ := hbig
    let mid := replace B x 0 + axis a
    have hmid : Mixed B mid :=
      ⟨a, haB, q, hq, by simp [mid, haB], by simp [mid, hq, hqa]⟩
    have hmid_out : AgreeOutside B mid x := by
      intro i hi
      have hia : i ≠ a := fun e => hi (e.symm ▸ haB)
      simp [mid, hi, hia]
    have hmixed {y : Cube ι} (hy : AgreeOutside B y x) (hym : Mixed B y) : F y = F mid :=
      mixed_values_equal F (fun _ hi _ hj => component_swap A b F hd hF hal hi hj)
        (fun _ hi _ h => block_active_context A b F hF hal hd hp hr hs hrp hsp hpr hps hi h)
        (agreeOutside_trans hy (fun i hi => (hmid_out i hi).symm)) hym hmid
    have exception (y : Cube ι) (hy : AgreeOutside B y x) (hy' : F y ≠ F mid) :
        ∀ i ∈ B, affine A b y i = y i := by
      obtain ⟨c, hc⟩ := not_mixed_homogeneous (fun h => hy' (hmixed hy h))
      intro i hi
      have hj : ∃ j ∈ B, i ≠ j := by
        by_cases h : i = a
        · subst i; exact ⟨q, hq, Ne.symm hqa⟩
        · exact ⟨a, haB, h⟩
      obtain ⟨j, hj, hij⟩ := hj
      have hflip := hmixed (agreeOutside_trans (agrees_after_flip y hi) hy)
        (mixed_flip hc hi hj hij)
      exact hal i i (diag_allowed A hd i) y (fun h => hy' (h.trans hflip))
    by_cases hx : F x = F mid
    · by_cases hz : F z = F mid
      · exact hz.trans hx.symm
      · have he := block_injective A b hA (component_subset A hS ha) hS hR hzx
          (fun i hi => (exception z hzx hz i hi).trans (replace_mem hi _ _))
        rw [he]
    · have hfix := exception x (fun _ _ => rfl) hx
      have he : z = x := funext fun i => by
        by_cases hi : i ∈ B
        · exact (replace_mem hi _ _).trans (hfix i hi)
        · exact hzx i hi
      rw [he]
  · have hB : B = {a} := by
      ext i
      simp only [mem_singleton]
      exact ⟨fun hi => by by_contra hn; exact hbig ⟨i, hi, hn⟩, fun h => h.symm ▸ haB⟩
    by_cases h : z a = x a
    · have he : z = x := funext fun i => by
        by_cases hi : i = a
        · simpa [hi] using h
        · exact hzx i (by simpa [hB] using hi)
      rw [he]
    · have he : z = x + axis a := by
        funext i
        by_cases hi : i = a
        · subst i
          rcases bit_cases (x a) with e | e <;> rcases bit_cases (z a) with e' | e' <;>
            simp_all [show (1 : Bit) + 1 = 0 by decide]
        · simp [hi, hzx i (by simpa [hB] using hi)]
      by_contra hn
      have hact : F x ≠ F (x + axis a) := fun e => hn (he ▸ e.symm)
      exact h ((replace_mem haB _ _).trans (hal a a (diag_allowed A hd a) x hact))

theorem aligned_bool_fixed (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (hd : ∀ i, A i i = 1) (F : Cube ι → Bool) (hF : IsIncreasingBool F)
    (hal : AlignedBool A b F) : F ∘ affine A b = F := by
  have step (S : Finset ι) (hS : ClosedRows A S) (x : Cube ι) :
      F (replace S x (affine A b x)) = F x := by
    induction S using Finset.strongInductionOn generalizing x
    rename_i S ih
    by_cases h : S.Nonempty
    · obtain ⟨a, ha, hR⟩ := source_component A hS h
      let B := component A a
      let y := replace B x (affine A b x)
      have hBy : F y = F x := block_replace_preserves A b hA hd F hF hal hS ha hR x
      have haB : a ∈ B := (mem_component A a a).mpr ⟨.refl, .refl⟩
      have hlt : S \ B ⊂ S := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset, fun he => ?_⟩
        exact (mem_sdiff.mp (he.symm ▸ ha)).2 haB
      have hy : F (replace (S \ B) y (affine A b y)) = F y := ih _ hlt hR y
      have hr : replace (S \ B) y (affine A b y) = replace S x (affine A b x) := by
        funext i
        by_cases hi : i ∈ S
        · by_cases hb : i ∈ B
          · simp [y, hi, hb]
          · have hiR : i ∈ S \ B := mem_sdiff.mpr ⟨hi, hb⟩
            rw [replace_mem hiR, replace_mem hi]
            exact affine_agree_rows A b hR
              (fun j hj => replace_notMem (mem_sdiff.mp hj).2 _ _) hiR
        · have hb : i ∉ B := fun hm => hi (component_subset A hS ha hm)
          simp [y, hi, hb]
      rw [hr] at hy
      exact hy.trans hBy
    · rw [not_nonempty_iff_eq_empty] at h
      have he : replace S x (affine A b x) = x := by
        funext i
        exact replace_notMem (by simp [h]) _ _
      rw [he]
  funext x
  have he : replace univ x (affine A b x) = affine A b x := by funext i; simp
  change F (affine A b x) = F x
  rw [← he]
  exact step univ (by simp [ClosedRows]) x

#print axioms aligned_bool_fixed

end Affine


