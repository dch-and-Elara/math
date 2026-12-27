import Tower.Kummer
import Mathlib.GroupTheory.Index

namespace Seven.Tower.Plane
variable {B P : Type} [AddCommGroup B] [AddCommGroup P]

/-- A detected alternating Cassels–Tate entry on the neighbour. -/
structure Cross (B P : Type) [AddCommGroup B] [AddCommGroup P] where
  pair : B →+ B →+ P
  alt : ∀ a, pair a a = 0
  x : B
  y : B
  x2 : (2:ℕ) • x = 0
  y2 : (2:ℕ) • y = 0
  entry : pair x y ≠ 0

namespace Cross
variable (C : Cross B P)

lemma rev : C.pair C.y C.x ≠ 0 := by
  intro h
  have e := C.alt (C.x+C.y)
  simp only [map_add,AddMonoidHom.add_apply,C.alt,h,zero_add,add_zero] at e
  exact C.entry e

def pick (p : Bool × Bool) : B :=
  (if p.1 then C.x else 0) + if p.2 then C.y else 0

lemma pick_two (p : Bool × Bool) : (2:ℕ) • C.pick p = 0 := by
  unfold pick
  rw [smul_add]
  split <;> split <;> simp [C.x2,C.y2]

lemma pick_inj : Function.Injective C.pick := by
  intro a b h
  have hx := congrArg (fun z => C.pair z C.y) h
  have hy := congrArg (fun z => C.pair z C.x) h
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [pick,C.alt,C.entry,Ne.symm C.entry,C.rev,Ne.symm C.rev] at hx hy ⊢

variable [Fintype (Two B)]

def pick₂ (p : Bool × Bool) : Two B := ⟨C.pick p,C.pick_two p⟩

include C in
lemma count {r : ℕ} (h : KummerCount B r 8) : r=0 ∧ Fintype.card (Two B) = 4 := by
  have hl := Fintype.card_le_of_injective C.pick₂
    (fun _ _ e => C.pick_inj (congrArg Subtype.val e))
  simp at hl
  unfold KummerCount at h
  cases r with
  | zero => norm_num at h; omega
  | succ r =>
    have : 0 < (2:ℕ)^r := by positivity
    rw [pow_succ,pow_succ] at h
    nlinarith

lemma full (hc : Fintype.card (Two B) = 4) (b : B) (hb : (2:ℕ) • b = 0) :
    b = 0 ∨ b = C.x ∨ b = C.y ∨ b = C.x+C.y := by
  have hs := ((Fintype.bijective_iff_injective_and_card C.pick₂).mpr
    ⟨fun _ _ e => C.pick_inj (congrArg Subtype.val e),by simp [hc]⟩).2
  obtain ⟨⟨i,j⟩,h⟩ := hs ⟨b,hb⟩
  have h' : b = C.pick (i,j) := (congrArg Subtype.val h).symm
  rw [h']
  cases i <;> cases j <;> simp [pick]

include C in
lemma lower (hc : Fintype.card (Two B) = 4) (b : B)
    (h : (2:ℕ) • ((2:ℕ) • b) = 0) : (2:ℕ) • b = 0 := by
  have vanish (t : B) (ht : (2:ℕ) • t = 0) : C.pair ((2:ℕ) • b) t = 0 := by
    rw [map_nsmul,AddMonoidHom.smul_apply,← map_nsmul,ht,map_zero]
  rcases C.full hc _ h with he|he|he|he
  · exact he
  · exact False.elim (C.entry (he ▸ vanish C.y C.y2))
  · exact False.elim (C.rev (he ▸ vanish C.x C.x2))
  · have hm := vanish C.y C.y2
    rw [he,map_add,AddMonoidHom.add_apply,C.alt,add_zero] at hm
    exact False.elim (C.entry hm)

include C in
theorem neighbor {r : ℕ} (h : KummerCount B r 8)
    (primary : ∀ x : B, ∃ n : ℕ, (2^n : ℕ) • x = 0) :
    r = 0 ∧ (∀ b : B, (2:ℕ) • b = 0) ∧ Nat.card B = 4 := by
  obtain ⟨hr,hc⟩ := C.count h
  have hb (b : B) : (2:ℕ) • b = 0 := by
    obtain ⟨n,hn⟩ := primary b
    induction n generalizing b with
    | zero => simp at hn; simp [hn]
    | succ n ih =>
      rw [pow_succ,mul_smul] at hn
      exact C.lower hc b (ih _ hn)
  let e : B ≃ Two B := ⟨fun x => ⟨x,hb x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact ⟨hr,hb,by rw [Nat.card_congr e,Nat.card_eq_fintype_card,hc]⟩

end Cross
#print axioms Cross.neighbor
end Seven.Tower.Plane
