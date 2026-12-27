import Affine.Symmetry

open scoped BigOperators
open Finset Matrix Relation

namespace Affine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def replace (S : Finset ι) (x y : Cube ι) : Cube ι := fun i => if i ∈ S then y i else x i

@[simp] theorem replace_mem {S : Finset ι} {i : ι} (h : i ∈ S) (x y : Cube ι) :
    replace S x y i = y i := by simp [replace, h]

@[simp] theorem replace_notMem {S : Finset ι} {i : ι} (h : i ∉ S) (x y : Cube ι) :
    replace S x y i = x i := by simp [replace, h]

def AgreeOutside (S : Finset ι) (x y : Cube ι) : Prop :=
  ∀ i ∉ S, x i = y i

theorem affine_agree_rows (A : Matrix ι ι Bit) (b : Cube ι) {S : Finset ι}
    (hS : ClosedRows A S) {x y : Cube ι} (hxy : ∀ i ∈ S, x i = y i)
    {i : ι} (hi : i ∈ S) : affine A b x i = affine A b y i := by
  simp only [affine, Pi.add_apply, mulVec, dotProduct]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · rw [hxy j hj]
  · simp [hS i hi j hj]

theorem closed_slice_injective (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    {S : Finset ι} (hS : ClosedRows A S) {x y : Cube ι} (hxy : AgreeOutside S x y)
    (hobs : ∀ i ∈ S, affine A b x i = affine A b y i) : x = y := by
  let ext (v : Cube S) : Cube ι := fun i => if h : i ∈ S then v ⟨i, h⟩ else 0
  let T (v : Cube S) : Cube S := fun i => affine A b (ext v) i
  have hre (z : Cube ι) (i : S) : T (fun j : S => z j) i = affine A b z i := by
    apply affine_agree_rows A b hS _ i.property
    intro j hj
    simp [ext, hj]
  have hsurj : Function.Surjective T := by
    intro v
    obtain ⟨z, hz⟩ := (affineEquiv A b hA).surjective (ext v)
    refine ⟨fun j => z j, ?_⟩
    funext i
    rw [hre]
    exact (congrFun hz i).trans (by simp [ext, i.property])
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have he : (fun i : S => x i) = fun i : S => y i := by
    apply hinj
    funext i
    rw [hre, hre, hobs i i.property]
  funext i
  by_cases hi : i ∈ S
  · exact congrFun he ⟨i, hi⟩
  · exact hxy i hi

theorem block_injective (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    {S B : Finset ι} (hB : B ⊆ S) (hS : ClosedRows A S)
    (hR : ClosedRows A (S \ B)) {x y : Cube ι} (hxy : AgreeOutside B x y)
    (hobs : ∀ i ∈ B, affine A b x i = affine A b y i) : x = y := by
  apply closed_slice_injective A b hA hS (fun i hi => hxy i (fun hb => hi (hB hb)))
  intro i hi
  by_cases hb : i ∈ B
  · exact hobs i hb
  · apply affine_agree_rows A b hR _ (mem_sdiff.mpr ⟨hi, hb⟩)
    exact fun j hj => hxy j (mem_sdiff.mp hj).2

theorem internal_neighbor (A : Matrix ι ι Bit) {a i j : ι}
    (hi : i ∈ component A a) (hj : j ∈ component A a) (hij : i ≠ j) :
    ∃ k ∈ component A a, k ≠ i ∧ A i k = 1 := by
  obtain ⟨hai, hia⟩ := (mem_component A a i).mp hi
  obtain ⟨haj, hja⟩ := (mem_component A a j).mp hj
  have path : Reaches A i j := hia.trans haj
  have aux {l : ι} (p : Reaches A i l) : Reaches A l a → l ≠ i →
      ∃ k ∈ component A a, k ≠ i ∧ A i k = 1 := by
    induction p with
    | refl => simp
    | @tail k l _ e ih =>
      intro hla hli
      have hkl : Reaches A k l := ReflTransGen.single (r := fun i j => A i j = 1) e
      by_cases hki : k = i
      · subst k
        exact ⟨l, (mem_component A a l).mpr ⟨hai.trans hkl, hla⟩, hli, e⟩
      · exact ih (hkl.trans hla) hki
  exact aux path hja (Ne.symm hij)

theorem block_mixed_row (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (hd : ∀ i, A i i = 1) {S : Finset ι} (hS : ClosedRows A S) {a : ι}
    (ha : a ∈ S) (hR : ClosedRows A (S \ component A a))
    (hbig : ∃ j ∈ component A a, j ≠ a) :
    ∃ i ∈ component A a, ∃ j ∈ component A a, j ≠ i ∧ A i j = 1 ∧
      ∃ k ∈ component A a, k ≠ i ∧ A i k = 0 := by
  let B := component A a
  have haB : a ∈ B := (mem_component A a a).mpr ⟨.refl, .refl⟩
  obtain ⟨q, hq, hqa⟩ := hbig
  have hz : ∃ i ∈ B, ∃ k ∈ B, A i k = 0 := by
    by_contra! h
    have hadd : ∀ i ∈ B, affine A b (axis a + axis q) i = affine A b 0 i := by
      intro i hi
      simp [affine, mulVec_add, mulVec_zero, (bit_cases _).resolve_left (h i hi a haB), (bit_cases _).resolve_left (h i hi q hq),
        show (1 : Bit) + 1 = 0 by decide]
    have e := block_injective A b hA (component_subset A hS ha) hS hR
      (x := axis a + axis q) (y := 0)
      (fun i hi => by
        have hia : i ≠ a := fun h => hi (h.symm ▸ haB)
        have hiq : i ≠ q := fun h => hi (h.symm ▸ hq)
        simp [hia, hiq])
      hadd
    have ea := congrFun e a
    simp [axis_other (Ne.symm hqa)] at ea
  obtain ⟨i, hi, k, hk, hik⟩ := hz
  have hki : k ≠ i := fun e => by subst k; rw [hd i] at hik; contradiction
  obtain ⟨j, hj, hji, hij⟩ := internal_neighbor A hi hk (Ne.symm hki)
  exact ⟨i, hi, j, hj, hji, hij, k, hk, hki, hik⟩

theorem active_transports {F : Cube ι → Bool} {i j : ι}
    (hs : SwapInvariant F i j) {x : Cube ι} (hx : F x ≠ F (x + axis i)) :
    F (x ∘ Equiv.swap i j) ≠ F ((x ∘ Equiv.swap i j) + axis j) := by
  have eh : (x ∘ Equiv.swap i j) + axis j = (x + axis i) ∘ Equiv.swap i j := by
    funext k
    by_cases hk : k = j
    · subst k; simp
    · have he : Equiv.swap i j k ≠ i := by
        intro h
        exact hk ((Equiv.swap i j).injective (h.trans (Equiv.swap_apply_right i j).symm))
      simp [hk, he]
  rw [eh, hs x, hs (x + axis i)]
  exact hx

theorem active_context_equal (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool)
    (hal : AlignedBool A b F) {B : Finset ι}
    (hsym : ∀ i ∈ B, ∀ j ∈ B, SwapInvariant F i j)
    {p : ι} (_hpi : p ∈ B) (hp : Allowed A p p)
    {r s : ι} (hr : r ∈ B) (hs : s ∈ B) (hrp : r ≠ p) (hsp : s ≠ p)
    (hR : A p r = 1) (hS : A p s = 0)
    {x : Cube ι} (hact : F x ≠ F (x + axis p)) :
    ∀ j ∈ B, ∀ k ∈ B, j ≠ p → k ≠ p → x j = x k := by
  have equal (j k : ι) (hj : j ∈ B) (hk : k ∈ B) (hjp : j ≠ p) (hkp : k ≠ p)
      (hjk : A p j ≠ A p k) : x j = x k := by
    by_contra h
    let z := x ∘ Equiv.swap j k
    have hz : z p = x p := by simp [z, Equiv.swap_apply_of_ne_of_ne, Ne.symm hjp, Ne.symm hkp]
    have eh : (x + axis p) ∘ Equiv.swap j k = z + axis p := by
      funext l
      by_cases hl : l = p
      · subst l; simp [z, Equiv.swap_apply_of_ne_of_ne, Ne.symm hjp, Ne.symm hkp]
      · have hn : Equiv.swap j k l ≠ p := by
          intro hh
          exact hl ((Equiv.swap j k).injective (hh.trans
            (Equiv.swap_apply_of_ne_of_ne (Ne.symm hjp) (Ne.symm hkp)).symm))
        simp [z, hl, hn]
    have hact' : F z ≠ F (z + axis p) := by
      rw [← eh, hsym j hj k hk, hsym j hj k hk]
      exact hact
    have h₁ := hal p p hp x hact
    have h₂ := hal p p hp z hact'
    have hshift : affine A b z p = affine A b x p + (A p j + A p k) := by
      change affine A b (x ∘ Equiv.swap j k) p = _
      rw [swap_flips_bits x h, affine_add, affine_add]
      simp [add_assoc]
    have hs' : A p j + A p k = 1 := by
      rcases bit_cases (A p j) with e | e <;> rcases bit_cases (A p k) with e' | e' <;>
        simp_all
    rw [hz, hshift, h₁, hs'] at h₂
    have bad : (1 : Bit) = 0 := add_left_cancel (h₂.trans (add_zero _).symm)
    contradiction
  have hrs := equal r s hr hs hrp hsp (by rw [hR, hS]; decide)
  have all (j : ι) (hj : j ∈ B) (hjp : j ≠ p) : x j = x r := by
    rcases bit_cases (A p j) with e | e
    · exact equal j r hj hr hjp hrp (by rw [e, hR]; decide)
    · exact (equal j s hj hs hjp hsp (by rw [e, hS]; decide)).trans hrs.symm
  exact fun j hj k hk hjp hkp => (all j hj hjp).trans (all k hk hkp).symm

theorem block_active_context (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool)
    (hF : IsIncreasingBool F) (hal : AlignedBool A b F) (hd : ∀ i, A i i = 1)
    {a p r s : ι} (hp : p ∈ component A a)
    (hr : r ∈ component A a) (hs : s ∈ component A a) (hrp : r ≠ p) (hsp : s ≠ p)
    (hR : A p r = 1) (hS : A p s = 0)
    {i : ι} (hi : i ∈ component A a) {x : Cube ι} (hx : F x ≠ F (x + axis i)) :
    ∀ j ∈ component A a, ∀ k ∈ component A a, j ≠ i → k ≠ i → x j = x k := by
  let σ := Equiv.swap i p
  have hsym {j k : ι} (hj : j ∈ component A a) (hk : k ∈ component A a) :=
    component_swap A b F hd hF hal hj hk
  have hh := active_context_equal A b F hal (fun i hi j hj => hsym hi hj) hp
    (diag_allowed A hd p) hr hs hrp hsp hR hS (active_transports (hsym hi hp) hx)
  have hm (j : ι) (hj : j ∈ component A a) (hne : j ≠ i) :
      σ j ∈ component A a ∧ σ j ≠ p := by
    constructor
    · by_cases h : j = p
      · subst j; simpa [σ] using hi
      · simpa [σ, Equiv.swap_apply_of_ne_of_ne hne h] using hj
    · intro h
      exact hne (σ.injective (h.trans (Equiv.swap_apply_left i p).symm))
  intro j hj k hk hji hki
  have he := hh (σ j) (hm j hj hji).1 (σ k) (hm k hk hki).1
    (hm j hj hji).2 (hm k hk hki).2
  simpa [σ, Function.comp_def] using he

end Affine

