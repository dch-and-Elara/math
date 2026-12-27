import Tower.RationalRank
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Tower.Packets
import Tower.TransferSeed
import Tower.Quadratic
import Descent.Archive

namespace Seven.Tower.Norm
open Seven.Tower.Matrix Seven.Tower.Packets Seven.Descent
noncomputable section

def oldJ (a b : Bool) :=
  if a then (if b then Archive.J3 else Archive.J1) else (if b then Archive.J2 else Archive.J0)
def oldB (a b : Bool) :=
  if a then (if b then Archive.B3 else Archive.B1) else (if b then Archive.B2 else Archive.B0)

theorem old_counts (a b : Bool) :
    ways (oldJ a b).columns 0 = (if a || b then 8 else 2) ∧
    ways (oldB a b).columns 0 = (if a || b then 8 else 2) := by
  cases a <;> cases b
  · exact ⟨Archive.J0_matrix ▸ J0_solutions,Archive.B0_matrix ▸ B0_solutions⟩
  · exact ⟨Archive.J2_matrix ▸ J2_solutions,Archive.B2_matrix ▸ B2_solutions⟩
  · exact ⟨Archive.J1_matrix ▸ J1_solutions,Archive.B1_matrix ▸ B1_solutions⟩
  · exact ⟨Archive.J3_matrix ▸ J3_solutions,Archive.B3_matrix ▸ B3_solutions⟩

/-- Rational descent inputs. Even for the initial twists no Sha order is supplied. -/
def Descent (A : Type) [AddCommGroup A] (s : Finset ℕ) (a b : Bool) (r : ℕ) : Prop :=
  ∃ (_ : Fintype (Two A)) (B : Type) (_ : AddCommGroup B) (_ : Fintype (Two B))
    (f : A →+ B) (g : B →+ A),
    (∀ y : B, ∃ k : ℕ, (2^k : ℕ) • y = 0) ∧ (∀ x, g (f x) = (2:ℕ) • x) ∧
    if s = ∅ then
      KummerCount A r (ways (oldJ a b).columns 0) ∧
      KummerCount B r (ways (oldB a b).columns 0) ∧
      ((a || b) = true → Function.Injective g ∧
        ∃ (P : Type) (_ : AddCommGroup P) (C : Plane.Cross B P) (q : A →+ A →+ P),
          (∀ x, (∀ y, q x y = 0) → x = 0) ∧ (∀ y x, C.pair y (f x) = q (g y) x))
    else
      ∃ (X Y : Type) (good : X → Bool → Prop) (old : Y → Bool → Bool → Prop)
        (p q : Y → Bool) (w : Bool → Y),
        Nat.card (JBase good) = ways (packetColumns a b).1 0 ∧
        Nat.card (BBase old p q) = ways (packetColumns a b).2.1 0 ∧
        Function.Injective w ∧ (∀ i, old (w i) false false ∧ p (w i) = false ∧ q (w i) = false) ∧
        KummerCount A r (Nat.card (JRows good (s.card-1))) ∧
        KummerCount B r (Nat.card (BRows old p q (s.card-1)))

def RationalData (A : Type) [AddCommGroup A] (s : Finset ℕ) (a b : Bool) : Prop :=
  ∃ r, Descent A s a b r

theorem Descent.zero {A : Type} [AddCommGroup A] {s : Finset ℕ} {a b : Bool}
    {r : ℕ} (h : Descent A s a b r) : r = 0 := by
  obtain ⟨_,B,_,_,f,g,hb,hd,h⟩ := h
  split at h
  · obtain ⟨_,hc,hp⟩ := h
    rw [(old_counts a b).2] at hc
    split at hc
    · rename_i ht
      obtain ⟨_,P,_,C,_⟩ := hp ht
      exact (C.neighbor hc hb).1
    exact Primes.Data.count_two hc
  · obtain ⟨X,Y,good,old,p,q,w,_,hb',hw,hands,_,hc⟩ := h
    have h0 := hb'.trans (packet_counts a b).2
    rw [Nat.card_congr (reduceB old p q _ (zero_seed old p q h0 w hw hands)),h0] at hc
    exact Primes.Data.count_two hc

theorem Descent.finite {A : Type} [AddCommGroup A] {s : Finset ℕ} {a b : Bool}
    (Y : Type) [AddCommGroup Y] [Module.Finite ℤ Y]
    (h : Descent A s a b (Module.finrank ℤ Y)) : Finite Y :=
  Module.finite_of_fg_torsion Y ((Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp h.zero)

private theorem elementary {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype (Two B)] {r : ℕ} (hc : KummerCount B r 2)
    (hb : ∀ y : B, ∃ k : ℕ, (2^k : ℕ) • y = 0)
    (f : A →+ B) (g : B →+ A) (hd : ∀ x, g (f x) = (2:ℕ) • x)
    (x : A) : (2:ℕ) • x = 0 := by
  have hpos : 0 < Fintype.card (Two B) := Fintype.card_pos_iff.mpr ⟨⟨0,smul_zero _⟩⟩
  have h1 : Fintype.card (Two B) = 1 := by
    unfold KummerCount at hc
    rw [pow_succ,mul_assoc,mul_left_comm] at hc
    have ht : 1 ≤ 2^r := Nat.one_le_pow r 2 (by decide)
    nlinarith
  rw [← hd,no_two_primary h1 hb (f x),map_zero]

theorem RationalData.card {A : Type} [AddCommGroup A] {s : Finset ℕ} {a b : Bool}
    (h : RationalData A s a b) : Nat.card A = 2 ^ Order.rational s a b := by
  obtain ⟨r,_,B,_,_,f,g,hb,hd,h⟩ := h
  unfold Order.rational
  split <;> rename_i hs
  · rw [ite_eq_left hs] at h
    obtain ⟨ha,hc,hp⟩ := h
    rw [(old_counts a b).1] at ha
    rw [(old_counts a b).2] at hc
    split <;> rename_i he
    · rw [ite_eq_left he] at ha hc
      obtain ⟨hi,P,_,C,q,sep,adj⟩ := hp he
      exact (C.group_four ha hc hb f g hi hd q sep adj).2.1
    · rw [ite_eq_right he] at ha hc
      have h0 := elementary hc hb f g hd
      let _ := Fintype.ofInjective (fun x : A => (⟨x,h0 x⟩ : Two A))
        (fun _ _ e => congrArg Subtype.val e)
      rw [Nat.card_eq_fintype_card]
      exact (neighbor_step r 0 ha hc hb f g hd).2.2.2
  · rw [ite_eq_right hs] at h
    obtain ⟨X,Y,good,old,p,q,w,hj,hb',hw,hands,ha,hc⟩ := h
    have h0 := hb'.trans (packet_counts a b).2
    have h1 := hc
    rw [Nat.card_congr (reduceB old p q _ (zero_seed old p q h0 w hw hands)),h0] at h1
    have hz := elementary h1 hb f g hd
    let _ := Fintype.ofInjective (fun x : A => (⟨x,hz x⟩ : Two A))
      (fun _ _ e => congrArg Subtype.val e)
    have hk := (all_pairs old p q a b (s.card-1) r good hj hb' w hw hands ha hc hb f g hd).2.2.2
    rw [Nat.card_eq_fintype_card,hk]
    have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hs)
    congr 1
    cases a <;> cases b <;> simp [packetColumns] <;> omega

end
#print axioms Descent.finite
#print axioms RationalData.card
end Seven.Tower.Norm
