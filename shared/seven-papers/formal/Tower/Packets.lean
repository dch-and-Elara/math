import Tower.Local
import Tower.Kummer

namespace Seven.Tower.Packets
open Seven.Tower.Matrix

variable {X Y : Type}

def extra (m : ℕ) (z : Fin m → Column) :=
  parity (fun t => t.1 ^^ t.2) (List.ofFn z)

def JBase (good : X → Bool → Prop) :=
  {a : X × Column // good a.1 (a.2.1 ^^ a.2.2)}

def JRows (good : X → Bool → Prop) (m : ℕ) :=
  {a : X × Column × (Fin m → Column) //
    good a.1 ((a.2.1.1 ^^ a.2.1.2) ^^ extra m a.2.2)}

/-- Absorb the parity of the appended valuation bits into one seed bit. -/
def absorb (good : X → Bool → Prop) (m : ℕ) :
    JRows good m ≃ JBase good × (Fin m → Column) where
  toFun a := (⟨(a.1.1,a.1.2.1.1,a.1.2.1.2 ^^ extra m a.1.2.2),
    by simpa [Bool.xor_assoc] using a.2⟩, a.1.2.2)
  invFun a := ⟨(a.1.1.1,(a.1.1.2.1,a.1.1.2.2 ^^ extra m a.2),a.2),
    by simpa [Bool.xor_assoc] using a.1.2⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv a := by
    apply Prod.ext
    · apply Subtype.ext; simp
    · rfl

lemma count_J (good : X → Bool → Prop) (m : ℕ) :
    Nat.card (JRows good m) = Nat.card (JBase good) * 2^(2*m) := by
  rw [Nat.card_congr (absorb good m),Nat.card_prod,Nat.card_fun,Nat.card_fin,pow_mul]
  congr 2
  simp [Column,Nat.card_eq_fintype_card]

def BBase (old : Y → Bool → Bool → Prop) (p q : Y → Bool) :=
  {y : Y // old y (q y) (p y)}

def BRows (old : Y → Bool → Bool → Prop) (p q : Y → Bool) (m : ℕ) :=
  {a : Y × List Column // a.2.length = m+1 ∧
    old a.1 (parity Prod.fst a.2) (parity Prod.snd a.2) ∧ rows (p a.1) (q a.1) false a.2}

def emptyBits (m : ℕ) : List Column := List.replicate m (false,false)

theorem empty_ok (m : ℕ) : parity Prod.fst (emptyBits m) = false ∧
    parity Prod.snd (emptyBits m) = false ∧ rows false false false (emptyBits m) := by
  induction m with
  | zero => simp [emptyBits,parity,rows]
  | succ m ih =>
    rw [show emptyBits (m+1) = (false,false)::emptyBits m from List.replicate_succ]
    simp [parity,rows,ih.1,ih.2.1,ih.2.2]

theorem unique_list (l : List Column) (h : ∀ x ∈ l, x = (false,false)) :
    l = emptyBits l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,show emptyBits (l.length+1) = (false,false)::emptyBits l.length
        from List.replicate_succ]
    exact congrArg₂ List.cons (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

variable (old : Y → Bool → Bool → Prop) (p q : Y → Bool)

/-- The two old branch lifts account for the entire two-element seed
kernel. Both marked bits therefore vanish on the seed. -/
lemma zero_seed (hc : Nat.card (BBase old p q) = 2)
    (w : Bool → Y) (hw : Function.Injective w)
    (h : ∀ i, old (w i) false false ∧ p (w i) = false ∧ q (w i) = false) :
    ∀ a : BBase old p q, p a.1 = false ∧ q a.1 = false := by
  let b : Bool → BBase old p q := fun i =>
    ⟨w i,by rw [(h i).2.2,(h i).2.1]; exact (h i).1⟩
  have : Finite (BBase old p q) := (Nat.card_pos_iff.mp (hc.symm ▸ (by decide : 0 < 2))).2
  have hb := (Nat.bijective_iff_injective_and_card b).mpr
    ⟨fun _ _ e => hw (congrArg Subtype.val e),by rw [hc,Nat.card_eq_fintype_card]; rfl⟩
  intro a
  obtain ⟨i,rfl⟩ := hb.2 a
  exact (h i).2

def reduceB (m : ℕ) (hz : ∀ a : BBase old p q, p a.1 = false ∧ q a.1 = false) :
    BRows old p q m ≃ BBase old p q where
  toFun a := ⟨a.1.1,by
    have hn : a.1.2 ≠ [] := fun e => by simpa [e] using a.2.1
    have hp : parity Prod.snd a.1.2 = p a.1.1 := by
      have hr := a.2.2.2
      cases e : a.1.2 with
      | nil => contradiction
      | cons _ _ => rw [e] at hr; exact hr.1
    have hq : parity Prod.fst a.1.2 = q a.1.1 := by simpa using lastRow a.2.2.2 hn
    rw [← hp,← hq]
    exact a.2.2.1⟩
  invFun a := ⟨(a.1,emptyBits (m+1)),by
    have h := a.2
    rw [(hz a).1,(hz a).2] at h
    exact ⟨List.length_replicate,by rw [(empty_ok _).1,(empty_ok _).2.1]; exact h,
      by rw [(hz a).1,(hz a).2]; exact (empty_ok _).2.2⟩⟩
  left_inv a := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change emptyBits (m+1) = a.1.2
    have hn : a.1.2 ≠ [] := fun e => by simpa [e] using a.2.1
    have rs := onePair_suffices old p q (fun _ => True)
      (fun y u v ho hp hq => by
        subst u; subst v
        exact ⟨trivial,(hz ⟨y,ho⟩).2,(hz ⟨y,ho⟩).1⟩) a.1.1 a.1.2 hn a.2.2.1 a.2.2.2
    exact ((unique_list _ rs.2).trans (congrArg emptyBits a.2.1)).symm
  right_inv _ := rfl

/-- One nonempty subset of m+1 prime pairs with either base twist.
The only matrix sizes on input are the actual seed kernels. -/
theorem all_pairs {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A]
    [Fintype (Two A)] [Fintype (Two B)] (u v : Bool) (m r : ℕ) (good : X → Bool → Prop)
    (seedJ : Nat.card (JBase good) = ways (packetColumns u v).1 0)
    (seedB : Nat.card (BBase old p q) = ways (packetColumns u v).2.1 0)
    (w : Bool → Y) (hw : Function.Injective w)
    (hands : ∀ i, old (w i) false false ∧ p (w i) = false ∧ q (w i) = false)
    (ha : KummerCount A r (Nat.card (JRows good m)))
    (hb : KummerCount B r (Nat.card (BRows old p q m)))
    (primary : ∀ x : B, ∃ n : ℕ, (2^n : ℕ) • x = 0)
    (f : A →+ B) (g : B →+ A) (dual : ∀ x, g (f x) = (2:ℕ) • x) :
    r = 0 ∧ (∀ x : B, x = 0) ∧ (∀ x : A, x+x = 0) ∧
    Fintype.card A = 2^((packetColumns u v).2.2+2*m) := by
  have h0 := seedB.trans (packet_counts u v).2
  rw [Nat.card_congr (reduceB old p q m (zero_seed old p q h0 w hw hands)),h0] at hb
  rw [count_J,seedJ,(packet_counts u v).1,← pow_add,
      show (packetColumns u v).2.2+1+2*m = (packetColumns u v).2.2+2*m+1 by omega] at ha
  exact neighbor_step r _ ha hb primary f g dual

#print axioms all_pairs
end Seven.Tower.Packets
