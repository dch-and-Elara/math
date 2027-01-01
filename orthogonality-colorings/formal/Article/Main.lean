import Article.Divides
import Article.Amplify

namespace OrthoColor
open Finset
open scoped Matrix
noncomputable section
set_option maxHeartbeats 730000

abbrev SignVector (n : ℕ) := {x : Fin n → ℝ // ∀ i, x i = 1 ∨ x i = -1}

/-- Literal formulation on the real sign vectors. No restriction on the
ranks is imposed, in particular the zero projection is allowed. -/
def Projective (n d c : ℕ) : Prop :=
  ∃ P : SignVector n → Fin c → Op d,
    (∀ x a, (P x a)ᴴ = P x a) ∧
    (∀ x a, P x a * P x a = P x a) ∧
    (∀ x, ∑ a, P x a = 1) ∧
    (∀ x y, (∑ i, x.val i * y.val i) = 0 → ∀ a, P x a * P y a = 0)

variable {n d c : ℕ}

theorem projective_iff : Projective n d c ↔ Admits n d c := by
  constructor
  · rintro ⟨P,h,k,s,e⟩
    exact ⟨fun a x => P (encode x) a,fun a x => h _ _,fun a x => k _ _,
      fun x => s _,fun a x y adj => e (encode x) (encode y) adj a⟩
  · rintro ⟨C⟩
    let f := Equiv.ofBijective _ (sign_bijective n)
    refine ⟨fun x a => C.P a (f.symm x),fun _ _ => C.herm _ _,fun _ _ => C.idem _ _,
      fun _ => C.cover _,?_⟩
    intro x y adj a
    apply C.edge
    change (∑ i, (f (f.symm x)).val i * (f (f.symm y)).val i) = 0
    rwa [f.apply_symm_apply,f.apply_symm_apply]

theorem irreflexive (hn : 0 < n) (x : Vertex n) : ¬ Adj x x := by simp [Adj,hn.ne']

theorem exists_coloring (n d : ℕ) (hn : 0 < n) : ∃ c, Projective n d c := by
  let e := Fintype.equivFin (Vertex n)
  refine ⟨Fintype.card (Vertex n),projective_iff.mpr ⟨fun a x => if e x = a then 1 else 0,?_,?_,?_,?_⟩⟩
  · intro a x;split <;> simp
  · intro a x;split <;> simp
  · intro x;simp
  · intro a x y h
    split_ifs with hx hy hy
    · exact (irreflexive hn x ((e.injective (hx.trans hy.symm)).symm ▸ h)).elim
    all_goals simp

open Classical in
def chromatic (n d : ℕ) := if hn : 0 < n then Nat.find (exists_coloring n d hn) else 0

theorem least (hn : 0 < n) (d : ℕ) :
    IsLeast {c | Projective n d c} (chromatic n d) := by
  classical
  rw [chromatic,dite_eq_left hn]
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem lower_bound (hn : 12 ≤ n) (dn : 4 ∣ n) (hd : 1 ≤ d)
    (h : Projective n d c) : n ≤ c := by
  obtain ⟨C⟩ := projective_iff.mp h
  exact C.bound dn (by omega) hd

theorem optimal (hn : 12 ≤ n) (dn : 4 ∣ n) (_hd : 1 ≤ d) :
    Projective n d n ↔ n ∣ d :=
  projective_iff.trans ⟨necessary dn hn,sufficient (by omega)⟩

/-- Theorem 1, for the minimum number of colors at fixed dimension. -/
theorem dimension_theorem (hn : 12 ≤ n) (dn : 4 ∣ n) (hd : 1 ≤ d) :
    n ≤ chromatic n d ∧ (chromatic n d = n ↔ n ∣ d) := by
  have h := least (n:=n) (by omega) d
  have lo := lower_bound hn dn hd h.1
  refine ⟨lo,?_,fun div => le_antisymm (h.2 ((optimal hn dn hd).mpr div)) lo⟩
  intro eq
  have spec : Projective n d (chromatic n d) := h.1
  rw [eq] at spec
  exact (optimal hn dn hd).mp spec

theorem gap (hn : 12 ≤ n) (dn : 4 ∣ n) (k : ℕ) (h : n*k < d) (g : d < n*(k+1)) :
    n < chromatic n d := by
  obtain ⟨b,e⟩ := dimension_theorem (d:=d) hn dn (by omega)
  apply lt_of_le_of_ne b
  intro eq
  obtain ⟨l,rfl⟩ := e.mp eq.symm
  have a := Nat.lt_of_mul_lt_mul_left h
  have t := Nat.lt_of_mul_lt_mul_left g
  omega

theorem one_extra (hn : 12 ≤ n) (dn : 4 ∣ n) : n < chromatic n (n+1) :=
  gap hn dn 1 (by simp) (by omega)

#print axioms dimension_theorem
#print axioms one_extra
end
end OrthoColor
