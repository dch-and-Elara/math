import Descent.GlobalSquares
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Seven.Descent.Global

open NumberField
noncomputable section

def Sq (L : Type*) [Field L] := Lˣ ⧸ (powMonoidHom (α := Lˣ) 2).range

instance (L : Type*) [Field L] : CommGroup (Sq L) :=
  inferInstanceAs (CommGroup (Lˣ ⧸ (powMonoidHom (α := Lˣ) 2).range))

def quotient (L : Type*) [Field L] : Lˣ →* Sq L := QuotientGroup.mk' (powMonoidHom (α := Lˣ) 2).range

section
variable {L : Type*} [Field L]

open Classical in
def cl (x : L) : Sq L := if h : x = 0 then 1 else quotient L (Units.mk0 x h)

theorem cl_unit (u : Lˣ) : cl (u : L) = quotient L u := by
  rw [cl,dite_eq_right u.ne_zero]
  exact congrArg _ (Units.ext rfl)

theorem cl_one : cl (1 : L) = 1 := by
  simpa using (cl_unit (1:Lˣ))

theorem cl_eq (x : L) : cl x = 1 ↔ IsSquare x := by
  by_cases h : x = 0
  · simp [h,cl]
  rw [cl,dite_eq_right h]
  change ((Units.mk0 x h : Lˣ) : Lˣ ⧸ (powMonoidHom (α := Lˣ) 2).range) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  let u := Units.mk0 x h
  change (∃ v : Lˣ, v^2 = u) ↔ IsSquare (u : L)
  rw [Units.isSquare_coe_iff]
  exact ⟨fun ⟨v,hv⟩ => ⟨v,hv.symm.trans (sq _)⟩,fun ⟨v,hv⟩ => ⟨v,(sq _).trans hv.symm⟩⟩

theorem cl_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : cl (x*y) = cl x * cl y := by
  rw [cl,dite_eq_right (mul_ne_zero hx hy),cl,dite_eq_right hx,cl,dite_eq_right hy,← map_mul]
  exact congrArg _ (Units.ext rfl)

theorem sq_id (x : Sq L) : x*x = 1 := by
  have surj : Function.Surjective (quotient L) :=
    QuotientGroup.mk'_surjective (powMonoidHom (α := Lˣ) 2).range
  obtain ⟨u,rfl⟩ := surj x
  rw [← map_mul,← cl_unit,cl_eq]
  exact ⟨u,rfl⟩

theorem sq_eq (x y : Sq L) : x*y = 1 ↔ x = y := by
  rw [← mul_left_cancel_iff (a := x),← mul_assoc,sq_id,one_mul,mul_one,eq_comm]

end

variable {M : Type*} [CommMonoid M]

def word : (xs : List M) → (Fin xs.length → Bool) → M
  | [], _ => 1
  | x::xs, f => (if f 0 then x else 1) * word xs (fun i => f i.succ)

theorem word_mem (xs : List M) (f : Fin xs.length → Bool) : word xs f ∈ products xs := by
  induction xs with
  | nil => simp [word,products]
  | cons x xs ih =>
    rw [word,products]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _,rfl⟩)
    · rw [one_mul]; exact List.mem_append_left _ (ih _)

theorem mem_word (xs : List M) {u : M} (h : u ∈ products xs) :
    ∃ f : Fin xs.length → Bool, word xs f = u := by
  induction xs generalizing u with
  | nil =>
    simp only [products,List.mem_singleton] at h
    exact ⟨fun _ => false,h.symm⟩
  | cons x xs ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨f,rfl⟩ := ih h
      exact ⟨Fin.cons false f,by simp [word]⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨f,rfl⟩ := ih hu
      exact ⟨Fin.cons true f,by simp [word]⟩

theorem one_mem_products (xs : List M) : (1:M) ∈ products xs := by
  induction xs with
  | nil => simp [products]
  | cons _ _ ih => exact List.mem_append_left _ ih

theorem mem_products {x : M} {xs : List M} (hx : x ∈ xs) : x ∈ products xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨1,one_mem_products _,mul_one _⟩)
    · exact List.mem_append_left _ (ih h)

theorem products_append (xs ys : List M) (x : M) :
    x ∈ products (xs ++ ys) ↔ ∃ a ∈ products xs, ∃ b ∈ products ys, x = a*b := by
  induction xs generalizing x with
  | nil => simp [products]
  | cons y xs ih =>
    simp only [List.cons_append,products,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨a,h,b,k,rfl⟩ | ⟨_,⟨a,h,b,k,rfl⟩,rfl⟩)
      · exact ⟨a,.inl h,b,k,rfl⟩
      · exact ⟨y*a,.inr ⟨a,h,rfl⟩,b,k,(mul_assoc _ _ _).symm⟩
    · rintro ⟨a,h,b,k,rfl⟩
      rcases h with h|⟨a,h,rfl⟩
      · exact .inl ⟨a,h,b,k,rfl⟩
      · exact .inr ⟨_,⟨a,h,b,k,rfl⟩,(mul_assoc _ _ _).symm⟩

section
variable {L : Type*} [Field L]

theorem products_mul {xs : List (Sq L)} {u v : Sq L} (hu : u ∈ products xs)
    (hv : v ∈ products xs) : u*v ∈ products xs := by
  induction xs generalizing u v with
  | nil => simp [products] at *
           simp [hu,hv]
  | cons x xs ih =>
    rw [products] at *
    rcases List.mem_append.mp hu with h | h <;> rcases List.mem_append.mp hv with k | k
    · exact List.mem_append_left _ (ih h k)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih h hb,mul_left_comm _ _ _⟩)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih hb k,(mul_assoc _ _ _).symm⟩)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp k
      rw [mul_mul_mul_comm,sq_id,one_mul]
      exact List.mem_append_left _ (ih hb hc)

def Free : List (Sq L) → Prop
  | [] => True
  | x::xs => x ∉ products xs ∧ Free xs

theorem Free.injective {xs : List (Sq L)} (h : Free xs) : Function.Injective (word xs) := by
  induction xs with
  | nil => exact fun f g _ => funext (fun i => Fin.elim0 i)
  | cons x xs ih =>
    obtain ⟨hn,hf⟩ := h
    intro f g he
    let u := word xs (fun i => f i.succ)
    let v := word xs (fun i => g i.succ)
    have hu : u ∈ products xs := word_mem _ _
    have hv : v ∈ products xs := word_mem _ _
    have h0 : f 0 = g 0 := by
      change (if f 0 then x else 1) * u = (if g 0 then x else 1) * v at he
      cases e : f 0 <;> cases d : g 0 <;> simp [e,d,one_mul] at he ⊢
      · apply hn
        have h := products_mul hu hv
        rwa [he,mul_assoc,sq_id,mul_one] at h
      · apply hn
        have h := products_mul hv hu
        rwa [← he,mul_assoc,sq_id,mul_one] at h
    rw [word,word,h0] at he
    have ht := ih hf (mul_left_cancel he)
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

theorem Free.card {xs : List (Sq L)} (h : Free xs) :
    Nat.card {x : Sq L // x ∈ products xs} = 2^xs.length := by
  have e : (Fin xs.length → Bool) ≃ {x : Sq L // x ∈ products xs} :=
    Equiv.ofBijective (fun f => ⟨word xs f,word_mem xs f⟩) ⟨fun _ _ he => h.injective
      (congrArg Subtype.val he),fun ⟨u,hu⟩ => by
        obtain ⟨f,hf⟩ := mem_word xs hu
        exact ⟨f,Subtype.ext hf⟩⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun]
  simp

end

end
end Seven.Descent.Global
