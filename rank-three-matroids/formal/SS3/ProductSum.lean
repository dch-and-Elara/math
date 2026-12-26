import SS3.Model

open scoped BigOperators

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

private theorem card_mul_sum_le_total (P Q : AddSubgroup G) (g : G → ℕ)
    (hg : Invariant Q g) (hi : Nat.card (P ⊓ Q : AddSubgroup G) = 1) (x : G) :
    let := Fintype.ofFinite P
    Nat.card Q * (∑ p : P, g (x + p.val)) ≤ total g := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite P
  let := Fintype.ofFinite Q
  let e (z : P × Q) : G := x + z.1.val + z.2.val
  have htriv := (Nat.card_eq_one_iff_unique.mp hi).1
  have hinj : Function.Injective e := by
    intro a b hab
    have hdiff : a.1.val - b.1.val = b.2.val - a.2.val := calc
      _ = (e a - e b) + (b.2.val - a.2.val) := by dsimp only [e]; abel
      _ = _ := by rw [hab, sub_self, zero_add]
    have hmem : a.1.val - b.1.val ∈ P ⊓ Q :=
      ⟨P.sub_mem a.1.property b.1.property, hdiff.symm ▸ Q.sub_mem b.2.property a.2.property⟩
    have hzero : a.1.val - b.1.val = 0 :=
      congrArg Subtype.val (htriv.elim (⟨_, hmem⟩ : (P ⊓ Q : AddSubgroup G)) 0)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero))
      (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hzero)).symm)
  have heval (p : P) (q : Q) : g (e (p, q)) = g (x + p.val) := hg _ _ q.property
  calc
    Nat.card Q * (∑ p : P, g (x + p.val)) = ∑ z : P × Q, g (e z) := by
      rw [Fintype.sum_prod_type, Nat.card_eq_fintype_card, Finset.mul_sum]
      simp only [heval, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    _ ≤ ∑ y : G, g y := Finset.sum_le_sum_of_injOn e hinj.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    _ = total g := (finsum_eq_sum_of_fintype g).symm

/-- Orthogonal translation periods bound the total of a pointwise product. -/
theorem total_product_le (P Q : AddSubgroup G) (f g : G → ℕ)
    (hf : Invariant P f) (hg : Invariant Q g) (hi : Nat.card (P ⊓ Q : AddSubgroup G) = 1) :
    Nat.card P * Nat.card Q * total (fun x => f x * g x) ≤ total f * total g := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite P
  have hshift (p : P) : (∑ x : G, f x * g (x + p.val)) = ∑ x : G, f x * g x := calc
    _ = ∑ x : G, f (x + p.val) * g (x + p.val) :=
      Finset.sum_congr rfl fun x _ => by rw [hf x p.val p.property]
    _ = _ := Equiv.sum_comp (Equiv.addRight p.val) (fun x => f x * g x)
  calc
    _ = Nat.card Q * (∑ p : P, ∑ x : G, f x * g (x + p.val)) := by
      rw [total, finsum_eq_sum_of_fintype]
      simp only [hshift, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
        Nat.nsmul_eq_mul]
      ac_rfl
    _ = ∑ x : G, f x * (Nat.card Q * (∑ p : P, g (x + p.val))) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      ac_rfl
    _ ≤ ∑ x : G, f x * total g := Finset.sum_le_sum fun x _ =>
      Nat.mul_le_mul_left (f x) (card_mul_sum_le_total P Q g hg hi x)
    _ = total f * total g := by rw [← Finset.sum_mul, show total f = _ from finsum_eq_sum_of_fintype f]

theorem total_product_bound (P Q : AddSubgroup G) (f g : G → ℕ)
    (hf : Invariant P f) (hg : Invariant Q g) (hi : Nat.card (P ⊓ Q : AddSubgroup G) = 1)
    (m n : ℕ) (h1 : total f ≤ Nat.card P * m) (h2 : total g ≤ Nat.card Q * n) :
    total (fun x => f x * g x) ≤ m * n := by
  have h := (total_product_le P Q f g hf hg hi).trans (Nat.mul_le_mul h1 h2)
  rw [show (Nat.card P * m) * (Nat.card Q * n) = (Nat.card P * Nat.card Q) * (m * n) by
    ac_rfl] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos Nat.card_pos Nat.card_pos)

end SS3
