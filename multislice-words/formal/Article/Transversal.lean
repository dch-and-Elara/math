import Article.Untouched

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {I B P G : Type} [Fintype B] [AddCommGroup G]
    {R K L : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {i : I}

theorem visible_slice {n : ℕ} (v : Narrow R (n-1) S f) (fr : frozen R S)
    {J : Finset B} (sub : letters S i ⊆ J) (size : J.card=n) (hi : i∈R)
    {x} (m : x∈S) (nz : f x ≠ 0)
    (small : ∀ j∈R, j≠i → (letters (slice S i (x i)) j).card < n)
    {c} (hc : c∈J) (ne : c≠x i) : ¬Narrow R (n-1) (slice S i c) f := by
  intro other
  let T := S \ slice S i c
  have k : Narrow R (n-1) T f := narrow_diff (slice_sub _ _ _) v other
  let A := slice S i (x i)
  let d := fun j => if j=i then (J.erase c).erase (x i) else (letters A j).erase (x j)
  have hX : x∈A := mem_slice.mpr ⟨m,rfl⟩
  have bound (j) (a : j∈R) : (d j).card < n-1 := by
    unfold d
    split
    · have e : x i∈J.erase c := mem_erase.mpr ⟨ne.symm,sub (mem_letters m _)⟩
      have := card_erase_add_one e
      have := card_erase_add_one hc
      omega
    next g =>
      have k := card_erase_add_one (mem_letters hX j)
      have y : (letters A j).card < n := small j a g
      omega
  have t : x∈T := mem_sdiff.mpr ⟨m,fun h => ne (mem_slice.mp h).2.symm⟩
  have avoid : Compress.good R d x := by
    intro j _
    unfold d
    split
    next e => subst j;exact notMem_erase _ _
    exact notMem_erase _ _
  obtain ⟨y,hy,ny,good⟩ := Compress.another k bound t nz avoid
  obtain ⟨ys,yc⟩ := mem_sdiff.mp hy
  have a : y i=x i := by
    by_contra l
    have g : y i≠c := fun e => yc (mem_slice.mpr ⟨ys,e⟩)
    apply good i hi
    simp only [d,ite_true]
    exact mem_erase.mpr ⟨l,mem_erase.mpr ⟨g,sub (mem_letters ys _)⟩⟩
  have yA : y∈A := mem_slice.mpr ⟨ys,a⟩
  apply ny
  funext j
  by_cases jR : j∈R
  · by_cases e : j=i
    · rw [e,a]
    by_contra l
    apply good j jR
    rw [show d j = _ from ite_eq_right e]
    exact mem_erase.mpr ⟨l,mem_letters yA j⟩
  exact fr _ ys _ m _ jR

omit [Fintype B] in
theorem pin_slice (S : Finset (Word I B)) (K : Finset I) (x) (i) (b) :
    slice (pin S K x) i b = pin (slice S i b) K x := by
  ext y;simp [and_assoc,and_comm]

omit [Fintype B] in
theorem pin_shrinks (A : Block R S f L) {x} (hx : x∈S) (h : i∈L) (n : i∉K)
    (cross : ∃ t∈L,t∈K) : (letters (pin S K x) i).card < L.card := by
  obtain ⟨t,ht,u⟩ := cross
  have neq : i≠t := fun e => n (e.symm ▸ u)
  have g : x t ∈ letters S i := by rw [←A.fills hx h];exact mem_image_of_mem _ ht
  have s : letters (pin S K x) i ⊆ (letters S i).erase (x t) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨p,k⟩ := mem_pin.mp hy
    exact mem_erase.mpr ⟨fun e => neq (A.distinct p h ht (e.trans (k t u).symm)),mem_letters p _⟩
  exact (card_le_card s).trans_lt ((card_erase_lt_of_mem g).trans_eq (A.full _ h))

end
end Multislice
