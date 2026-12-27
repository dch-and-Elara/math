import Affine.Support

open scoped BigOperators
open Finset Matrix Relation

namespace Affine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def AlignedBool (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool) : Prop :=
  ∀ j i, Allowed A j i → ∀ x, F x ≠ F (x + axis i) → affine A b x j = x i

theorem diag_allowed (A : Matrix ι ι Bit) (hd : ∀ i, A i i = 1) (i : ι) :
    Allowed A i i := ⟨Equiv.refl _, hd, rfl⟩

theorem bool_no_parallel (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool)
    (hal : AlignedBool A b F) {r i j : ι} (hi : Allowed A r i) (hj : A r j = 1)
    (hij : i ≠ j) (x : Cube ι) (h : F x ≠ F (x + axis i)) :
    F (x + axis j) = F (x + axis j + axis i) := by
  by_contra h'
  have h0 := hal r i hi x h
  have h1 := hal r i hi (x + axis j) h'
  rw [obs_flips A b hj, h0] at h1
  simp only [Pi.add_apply, axis_other hij, add_zero] at h1
  have hz : (1 : Bit) = 0 := add_left_cancel (h1.trans (add_zero _).symm)
  contradiction

theorem square_midpoints (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool)
    (hF : IsIncreasingBool F) (hal : AlignedBool A b F) {r i j : ι}
    (hi : Allowed A r i) (hj : Allowed A r j) (hij : i ≠ j) (x : Cube ι)
    (xi : x i = 0) (xj : x j = 0) :
    F (x + axis i) = F (x + axis j) := by
  have hRi : A r i = 1 := by obtain ⟨e, he, h⟩ := hi; simpa [h] using he r
  have hRj : A r j = 1 := by obtain ⟨e, he, h⟩ := hj; simpa [h] using he r
  have hbasei := hF x i xi
  have hbasej := hF x j xj
  have htopi := hF (x + axis j) i (by simp [hij, xi])
  have htopj := hF (x + axis i) j (by simp [hij.symm, xj])
  have hcomm : x + axis i + axis j = x + axis j + axis i := by abel
  rw [hcomm] at htopj
  have htf : ¬ (true ≤ false) := by decide
  cases hi' : F (x + axis i) <;> cases hj' : F (x + axis j)
  · rfl
  · have hx : F x = false := by
      cases hx : F x
      · rfl
      · rw [hx, hi'] at hbasei
        exact (htf hbasei).elim
    have ht : F (x + axis j + axis i) = true := by
      cases ht : F (x + axis j + axis i)
      · rw [hj', ht] at htopi
        exact (htf htopi).elim
      · rfl
    have h := bool_no_parallel A b F hal hj hRi (Ne.symm hij) x (by simp [hx, hj'])
    simp [hcomm, hi', ht] at h
  · have hx : F x = false := by
      cases hx : F x
      · rfl
      · rw [hx, hj'] at hbasej
        exact (htf hbasej).elim
    have ht : F (x + axis j + axis i) = true := by
      cases ht : F (x + axis j + axis i)
      · rw [hi', ht] at htopj
        exact (htf htopj).elim
      · rfl
    have h := bool_no_parallel A b F hal hi hRj hij x (by simp [hx, hi'])
    simp [hj', ht] at h
  · rfl

def SwapInvariant (F : Cube ι → Bool) (i j : ι) : Prop :=
  ∀ x : Cube ι, F (x ∘ Equiv.swap i j) = F x

theorem swapInvariant_refl (F : Cube ι → Bool) (i : ι) : SwapInvariant F i i := by
  intro x
  simp

theorem swapInvariant_symm {F : Cube ι → Bool} {i j : ι} (h : SwapInvariant F i j) :
    SwapInvariant F j i := by
  intro x
  rw [Equiv.swap_comm]
  exact h x

theorem swapInvariant_trans {F : Cube ι → Bool} {i j k : ι}
    (h : SwapInvariant F i j) (h' : SwapInvariant F j k) : SwapInvariant F i k := by
  by_cases hij : i = j
  · subst j; exact h'
  by_cases hjk : j = k
  · subst k; exact h
  by_cases hik : i = k
  · subst k; exact swapInvariant_refl F i
  have hji : j ≠ i := Ne.symm hij
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  intro x
  have he : x ∘ Equiv.swap i k =
      ((x ∘ Equiv.swap i j) ∘ Equiv.swap j k) ∘ Equiv.swap i j := by
    funext l
    by_cases li : l = i
    · subst l; simp [hij, hjk, hik, hji, hki, hkj, Equiv.swap_apply_def]
    by_cases lj : l = j
    · subst l; simp [hij, hjk, hik, hji, hki, hkj, Equiv.swap_apply_def]
    by_cases lk : l = k
    · subst l; simp [hij, hjk, hik, hji, hki, hkj, Equiv.swap_apply_def]
    simp [Equiv.swap_apply_of_ne_of_ne, li, lj, lk]
  rw [he, h, h', h]

theorem swap_same_bits (x : Cube ι) {i j : ι} (he : x i = x j) :
    x ∘ Equiv.swap i j = x := by
  funext k
  by_cases hk : k = i
  · subst k; simpa using he.symm
  by_cases hk' : k = j
  · subst k; simpa using he
  simp [Equiv.swap_apply_of_ne_of_ne, hk, hk']

theorem swap_flips_bits (x : Cube ι) {i j : ι} (he : x i ≠ x j) :
    x ∘ Equiv.swap i j = x + axis i + axis j := by
  have hij : i ≠ j := fun h => he (congrArg x h)
  have hbits : x j = x i + 1 ∧ x i = x j + 1 := by
    rcases bit_cases (x i) with hi | hi <;> rcases bit_cases (x j) with hj | hj <;>
      simp_all [show (1 : Bit) + 1 = 0 by decide]
  funext k
  by_cases hk : k = i
  · subst k; simpa [hij] using hbits.1
  by_cases hk' : k = j
  · subst k; simpa [hij.symm] using hbits.2
  simp [Equiv.swap_apply_of_ne_of_ne, hk, hk']

theorem allowed_pair_swap (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool)
    (hF : IsIncreasingBool F) (hal : AlignedBool A b F) {r i j : ι}
    (hi : Allowed A r i) (hj : Allowed A r j) :
    SwapInvariant F i j := by
  by_cases h : i = j
  · subst j; exact swapInvariant_refl F i
  intro x
  by_cases hx : x i = x j
  · rw [swap_same_bits x hx]
  rw [swap_flips_bits x hx]
  rcases bit_cases (x i) with z | z
  · have w : x j = 1 := (bit_cases _).resolve_left (fun w => hx (z.trans w.symm))
    have hsq := square_midpoints A b F hF hal hi hj h (x + axis j)
      (by simp [z, h]) (by simp [w, show (1 : Bit) + 1 = 0 by decide])
    rw [flip_twice] at hsq
    convert hsq using 2; abel
  · have w : x j = 0 := (bit_cases _).resolve_right (fun w => hx (z.trans w.symm))
    have hsq := square_midpoints A b F hF hal hi hj h (x + axis i)
      (by simp [z, show (1 : Bit) + 1 = 0 by decide]) (by simp [w, Ne.symm h])
    rw [flip_twice] at hsq
    exact hsq.symm

theorem component_swap (A : Matrix ι ι Bit) (b : Cube ι) (F : Cube ι → Bool)
    (hd : ∀ i, A i i = 1) (hF : IsIncreasingBool F) (hal : AlignedBool A b F)
    {a i j : ι} (hi : i ∈ component A a) (hj : j ∈ component A a) :
    SwapInvariant F i j := by
  have aux {s t : ι} (p : Reaches A s t) :
      Reaches A t s → SwapInvariant F s t := by
    induction p with
    | refl => exact fun _ => swapInvariant_refl F _
    | @tail k l path e ih =>
      intro hls
      have hkl : Reaches A k l := ReflTransGen.single (r := fun i j => A i j = 1) e
      exact swapInvariant_trans (ih (hkl.trans hls))
        (allowed_pair_swap A b F hF hal (diag_allowed A hd k)
          (internal_allowed A hd e (hls.trans path)))
  obtain ⟨hai, hia⟩ := (mem_component A a i).mp hi
  obtain ⟨haj, hja⟩ := (mem_component A a j).mp hj
  exact aux (hia.trans haj) (hja.trans hai)

end Affine


