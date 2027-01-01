import Article.Codes

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1160000

variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {μ : P → ℕ} {ν : B → ℕ} {f : Word I B → G}

theorem restricting (h : Checks univ μ univ f) : Checks univ μ (supp f) f := by
  intro c g x
  have e : (∑ y ∈ supp f with table univ c y = table univ c x, f y) =
      ∑ y : Word I B with table univ c y = table univ c x, f y := by
    apply sum_subset (filter_subset_filter _ (subset_univ _))
    intro y hy n
    by_contra nz
    exact n (mem_filter.mpr ⟨mem_supp.mpr nz,(mem_filter.mp hy).2⟩)
  exact e.trans (h c g x)

theorem valid_of (len : Fintype.card I = size μ) (h : f ∈ CCode I G μ ν) (n : f≠0) :
    Valid univ μ (supp f) f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp n
  exact ⟨restricting h.2,by simpa,by simp [frozen],
    fun y hy z hz => (h.1 _ (mem_supp.mp hy)).trans (h.1 _ (mem_supp.mp hz)).symm,
    fun _ => mem_supp.mp,⟨x,mem_supp.mpr hx⟩⟩

theorem weight_bound (len : Fintype.card I = size μ)
    (h : f ∈ CCode I G μ ν) (n : f≠0) : price μ ≤ (supp f).card := weight (valid_of len h n)

theorem anchor_alt (len : Fintype.card I = size μ)
    {x : Word I B} (w : content univ x=ν) (e : Fits univ x μ)
    (c : G) (n : c≠0) :
    ∃ f ∈ ACode I G μ ν, f x = c ∧ (supp f).card = price μ := by
  obtain ⟨b,g⟩ := global_place e len
  have u := alt_value g c 1
  exact ⟨alt b x c,alt_mem g.slots w _,by simpa [twists] using u,alt_weight g n⟩

def Realizable (I : Type) [Fintype I] (ν : B → ℕ) (μ : P → ℕ) :=
  ∃ x : Word I B, content univ x=ν ∧ Fits univ x μ

theorem minimum (len : Fintype.card I = size μ) (D : AddSubgroup (Word I B → G))
    (le : ACode I G μ ν ≤ D) (ge : D ≤ CCode I G μ ν) (r : Realizable I ν μ)
    [Nontrivial G] :
    IsLeast {n : ℕ | ∃ f ∈ D, f≠0 ∧ (supp f).card=n} (price μ) := by
  obtain ⟨x,w,e⟩ := r
  obtain ⟨c,n⟩ := exists_ne (0:G)
  obtain ⟨f,h,k,s⟩ := anchor_alt len w e c n
  refine ⟨⟨f,le h,fun b => n (k.symm.trans (congrFun b x)),s⟩,?_⟩
  rintro _ ⟨y,g,m,rfl⟩
  exact weight_bound len (ge g) m

theorem criterion (len : Fintype.card I = size μ) (D : AddSubgroup (Word I B → G))
    (le : ACode I G μ ν ≤ D) (ge : D ≤ CCode I G μ ν) :
    D ≠ ⊥ ↔ Nontrivial G ∧ Realizable I ν μ := by
  constructor
  · intro h
    have ex : ∃ f ∈ D, f ≠ 0 := by
      by_contra! t
      exact h (eq_bot_iff.mpr (fun f hf => t f hf))
    obtain ⟨f,hf,n⟩ := ex
    obtain ⟨x,hx⟩ := Function.ne_iff.mp n
    have e := ge hf
    exact ⟨⟨f x,0,hx⟩,x,e.1 _ hx,(valid_of len e n).fits (mem_supp.mpr hx)⟩
  rintro ⟨u,h⟩ b
  obtain ⟨f,m,n,_⟩ := (minimum len D le ge h).1
  exact n (show f ∈ (⊥ : AddSubgroup _) from b ▸ m)

theorem unique_anchor (len : Fintype.card I = size μ) {g : Word I B → G}
    (a : f ∈ CCode I G μ ν) (b : g ∈ CCode I G μ ν) (opt : (supp f).card = price μ)
    (s : supp g ⊆ supp f) (x : Word I B) (hx : f x≠0) (e : f x = g x) : f=g := by
  by_contra ne
  have lb := weight_bound len ((CCode I G μ ν).sub_mem a b) (sub_ne_zero.mpr ne)
  have u : supp (f-g) ⊆ (supp f).erase x := by
    intro y hy
    have r := mem_supp.mp hy
    refine mem_erase.mpr ⟨fun q => r (by rw [q,Pi.sub_apply,e,sub_self]),?_⟩
    by_contra h
    have gf := mt (fun t => s t) h
    simp only [mem_supp,not_not] at h gf
    exact r (by simp [h,gf])
  have h := lb.trans (card_le_card u)
  have k := card_erase_lt_of_mem (mem_supp.mpr hx)
  omega

#print axioms minimum
#print axioms criterion
end
end Multislice
