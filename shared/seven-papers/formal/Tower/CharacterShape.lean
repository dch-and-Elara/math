import Tower.NormMain
import Tower.TwistParameters
import Tower.Height

namespace Seven.Tower.Norm
open Primes Primes.Data Seven.Characters Finset Seven.Tower.Packets
noncomputable section

private theorem elementaryOfTwo {A B : Type} [AddCommGroup A] [AddCommGroup B]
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


def exceptional (s : Finset ℕ) (a b : Bool) : Prop := s = ∅ ∧ (a || b) = true

theorem RationalData.shape {A : Type} [AddCommGroup A] {s : Finset ℕ} {a b : Bool}
    (h : RationalData A s a b) :
    (exceptional s a b → Nonempty (Height.Plane ≃+ A)) ∧
    (¬ exceptional s a b → ∀ x : A, (2:ℕ) • x = 0) := by
  obtain ⟨r,_,B,_,_,f,g,hb,hd,h⟩ := h
  split at h
  · rename_i hs
    obtain ⟨ha,hc,hp⟩ := h
    rw [(old_counts a b).1] at ha
    rw [(old_counts a b).2] at hc
    split at ha <;> rename_i he
    · rw [ite_eq_left he] at hc
      obtain ⟨hi,P,_,C,q,sep,adj⟩ := hp he
      exact ⟨fun _ => (C.group_four ha hc hb f g hi hd q sep adj).2.2,
        fun nh => (nh ⟨hs,he⟩).elim⟩
    rw [ite_eq_right he] at hc
    exact ⟨fun he' => (he he'.2).elim, fun _ => elementaryOfTwo hc hb f g hd⟩
  · rename_i hs
    obtain ⟨X,Y,good,old,p,q,w,_,hb',hw,hands,_,hc⟩ := h
    have h0 := hb'.trans (packet_counts a b).2
    rw [Nat.card_congr (reduceB old p q _ (zero_seed old p q h0 w hw hands)),h0] at hc
    exact ⟨fun h => (hs h.1).elim,fun _ => elementaryOfTwo hc hb f g hd⟩

theorem RationalData.four {A : Type} [AddCommGroup A] {s : Finset ℕ} {a b : Bool}
    (h : RationalData A s a b) (x : A) : (4:ℕ) • x = 0 := by
  by_cases he : exceptional s a b
  · obtain ⟨e⟩ := h.shape.1 he
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    rw [← map_nsmul,show (4:ℕ) • (u,v) = (0 : Height.Plane) by
      fin_cases u <;> fin_cases v <;> decide,map_zero]
  rw [show (4:ℕ)=2*2 by decide,mul_smul,h.shape.2 he]

variable (D : Data) {m : ℕ}

def selectedPairs (a : Cube (m+2)) := (pairs a).map (Fin.valEmbedding)

theorem selectedPairs_sub (a : Cube (m+2)) : selectedPairs a ⊆ range m := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact mem_range.mpr i.isLt

theorem parameter (a : Cube (m+2)) :
    D.twist a = baseTwist D (selectedPairs a) (firstBit a) (secondBit a) := by
  rw [twist_eq,(D.twist_decomposition a).1, selectedPairs,prod_map]
  have e (u v : Bool) : (baseRun u v).twist = (oldJ u v).twist := by
    cases u <;> cases v <;> decide +kernel
  rw [e]
  rfl

theorem Inputs.character {Y : ℕ → ℚ → Type} [∀ n d, AddCommGroup (Y n d)]
    (H : Inputs D Y m) (a : Cube (m+2)) :
    RationalData (Y 0 (D.twist a)) (selectedPairs a) (firstBit a) (secondBit a) := by
  rw [parameter]
  exact H.rational _ (selectedPairs_sub a) _ _

end
#print axioms RationalData.shape
#print axioms RationalData.four
#print axioms Inputs.character
end Seven.Tower.Norm
