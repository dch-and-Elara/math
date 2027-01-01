import Article.Repeated

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1020000

variable {I B P G : Type} [Fintype P] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j : I} {b c : B} {x y : Word I B}

theorem determine (h : sameContent R S) (t : frozen R S)
    (hx : x∈S) (hy : y∈S) (i : I) (g : ∀ k∈R, k≠i → y k=x k) : y=x := by
  funext j
  by_cases n : j∈R
  · by_cases e : j=i
    · subst i
      have u := congrFun (h _ hy _ hx) (y j)
      have eq : content (R.erase j) y (y j) = content (R.erase j) x (y j) := by
        exact sum_congr rfl fun k hk => by
          rw [g _ (mem_erase.mp hk).2 (mem_erase.mp hk).1]
      have de (w : Word I B) : content R w (y j) =
          (if w j=y j then 1 else 0)+content (R.erase j) w (y j) := (add_sum_erase _ _ n).symm
      rw [de,de,eq] at u
      by_contra ne
      simp [Ne.symm ne] at u
    exact g j n e
  exact t _ hy _ hx _ n

structure Top (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B))
    (f : Word I B → G) (a : P) : Prop extends Stage R μ S f a where
  strict : ∀ t, t≠a → μ t < μ a

theorem Stage.single (H : Stage R μ S f a) (n : number (shorten μ a) (μ a)=0) :
    Top R μ S f a := by
  refine ⟨H,fun t h => lt_of_le_of_ne (H.tall t) ?_⟩
  intro eq
  have g := Stage.unshortened eq h
  omega

abbrev row (S : Finset (Word I B)) (i : I) (b : B) (j : I) := letters (slice S i b) j

namespace Top
variable (H : Top R μ S f a)
include H

theorem bounds (hi : Full R S (μ a) i) (hb : b∈letters S i) (j) :
    (row S i b j).card ≤ μ a - 1 := by
  have g := H.big
  apply (H.lower i hi b hb).bounds (by omega) _ j
  intro t
  by_cases e : t=a
  · rw [e,shorten,Function.update_self]
  rw [shorten,Function.update_of_ne e]
  have := H.strict _ e
  omega

theorem box [Fintype B] (hi : Full R S (μ a) i) (hx : x∈S)
    (hc : c∈letters S i) (ne : c≠x i)
    (d : I → Finset B) (small : ∀ j∈R, j≠i → (d j).card < μ a-1)
    (avoid : ∀ j∈R, j≠i → x j ∉ d j) :
    ∃ y∈S, y≠x ∧ (y i=x i ∨ y i=c) ∧ (∀ j∈R, j≠i → y j ∉ d j) := by
  let z := ((letters S i).erase c).erase (x i)
  let q := Function.update d i z
  have bound (j) (k : j∈R) : (q j).card < μ a-1 := by
    by_cases e : j=i
    · subst j
      have h := card_erase_add_one hc
      have t := card_erase_add_one (mem_erase.mpr ⟨ne.symm,mem_letters hx i⟩ :
        x i ∈ (letters S i).erase c)
      have g := hi.2
      rw [show q i=z from Function.update_self _ _ _]
      unfold z;omega
    rw [show q j = d j from Function.update_of_ne e _ _]
    exact small _ k e
  have good : Compress.good R q x := by
    intro j k
    by_cases e : j=i
    · subst j;rw [show q i=z from Function.update_self _ _ _];exact notMem_erase _ _
    rw [show q j=d j from Function.update_of_ne e _ _];exact avoid _ k e
  obtain ⟨w,h,n,m⟩ := Compress.another (narrow H.valid H.tall H.pos) bound hx (H.valid.nz _ hx) good
  refine ⟨w,h,n,?_,fun j l e => ?_⟩
  · by_contra! f
    apply m _ hi.1
    rw [show q i=z from Function.update_self _ _ _]
    exact mem_erase.mpr ⟨f.1,mem_erase.mpr ⟨f.2,mem_letters h _⟩⟩
  have := m j l
  rwa [show q j=d j from Function.update_of_ne e _ _] at this

end Top
end
end Multislice
