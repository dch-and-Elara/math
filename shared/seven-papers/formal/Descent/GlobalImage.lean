import Descent.GlobalLocal

namespace Seven.Descent.Global

open NumberField
noncomputable section

def pick {M : Type*} [CommMonoid M] : List M → List Bool → M
  | x::xs, b::bs => (if b then x else 1) * pick xs bs
  | _, _ => 1

section
variable {M N : Type*} [CommMonoid M] [CommMonoid N]

theorem word_pick (xs : List M) (b : Fin xs.length → Bool) :
    word xs b = pick xs (List.ofFn b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change _ = pick (x::xs) (List.ofFn (n := xs.length+1) b)
    rw [List.ofFn_succ,pick,word,ih]

theorem pick_map (f : M →* N) (xs : List M) (b : List Bool) :
    f (pick xs b) = pick (xs.map f) b := by
  induction xs generalizing b with
  | nil => simp [pick]
  | cons x xs ih =>
    cases b with
    | nil => simp [pick]
    | cons b bs => cases b <;> simp [pick,ih]

theorem decode_pick (f : ℕ → M) (zero : f 0 = 1)
    (add : ∀ x y, f (x ^^^ y) = f x * f y) (g : List ℕ) (b : List Bool) :
    pick (g.map f) b = f (evalList g b) := by
  induction g generalizing b with
  | nil => simp [pick,evalList,zero]
  | cons x xs ih =>
    cases b with
    | nil => simp [pick,evalList,zero]
    | cons b bs => cases b <;> simp [pick,evalList,ih,add]

end

/-- A row is realised if all its recorded representatives have the indicated
local squareclasses and the mask coordinates used on this row separate them. -/
structure Realized (r : Run) (row : LocalRow) where
  w : List ℕ
  g : List ℕ
  l : List ℕ
  projected : Projected row w g l
  decode : ℕ → Fibre r.side row.place
  zero : decode 0 = 1
  add : ∀ x y, decode (x ^^^ y) = decode x * decode y
  inj : Set.InjOn decode {x | x ∈ g.foldl extendSpan (spanOf w)}
  witness : imageOf r row = w.map decode
  cols : columnsAt r row = g.map decode

variable {r : Run} {row : LocalRow}

theorem contained_span {M : Type*} [CommGroup M] (I : Subgroup M) (f : ℕ → M)
    (zero : f 0 = 1) (add : ∀ x y, f (x ^^^ y) = f x * f y) (w : List ℕ)
    (hw : ∀ x ∈ w, f x ∈ I) : ∀ x ∈ spanOf w, f x ∈ I := by
  suffices ∀ s : List ℕ, (∀ x ∈ s, f x ∈ I) → ∀ x ∈ w.foldl extendSpan s, f x ∈ I from
    this [0] (by simp [zero])
  induction w with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro s hs
    apply ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    unfold extendSpan
    split
    · exact hs
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hs z h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [add]
    exact I.mul_mem (hw x (by simp)) (hs y hy)

theorem Realized.exhausts (d : Realized r row)
    (I : Subgroup (Fibre r.side row.place)) (fi : Finite I)
    (hw : ∀ x ∈ imageOf r row, x ∈ I) (bound : Nat.card I ≤ 2^row.dimension)
    (z : Fibre r.side row.place) : z ∈ I ↔ ∃ x ∈ spanOf d.w, d.decode x = z := by
  classical
  have hmem := contained_span I d.decode d.zero d.add d.w (fun x hx =>
    hw _ (by rw [d.witness]; exact List.mem_map.mpr ⟨x,hx,rfl⟩))
  let W := {x : ℕ // x ∈ spanOf d.w}
  let f : W → I := fun x => ⟨d.decode x.val,hmem x.val x.property⟩
  have hinj : Function.Injective f := fun x y h => Subtype.ext
    (d.inj ((prefix_fold (spanOf d.w) d.g).subset x.property)
      ((prefix_fold (spanOf d.w) d.g).subset y.property)
      (congrArg (fun u : I => u.val) h))
  have hcard : Nat.card W = 2^row.dimension := by
    have e : W ≃ ↥(spanOf d.w).toFinset :=
      Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
      List.toFinset_card_of_nodup (spanLaw _).nodup,d.projected.witnessCount]
  have hb := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj,(Nat.card_le_card_of_injective f hinj).antisymm (bound.trans_eq hcard.symm)⟩
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := hb.2 ⟨z,hz⟩
    exact ⟨x,x.property,congrArg Subtype.val hx⟩
  · rintro ⟨x,hx,rfl⟩
    exact hmem x hx

theorem Realized.local_test (d : Realized r row)
    (I : Subgroup (Fibre r.side row.place)) (fi : Finite I)
    (hw : ∀ x ∈ imageOf r row, x ∈ I) (bound : Nat.card I ≤ 2^row.dimension)
    (b : List Bool) :
    localize r.side row.place (pick (classes r) b) ∈ I ↔ evalList row.quotient b = 0 := by
  rw [d.exhausts I fi hw bound,pick_map,← columnsAt,d.cols,
    decode_pick _ d.zero d.add,d.projected.selection]
  have hm : evalList d.g b ∈ d.g.foldl extendSpan (spanOf d.w) := by
    let S := d.g.foldl extendSpan (spanOf d.w)
    have hs : SpanLaw S := (spanLaw _).fold d.g
    suffices ∀ xs, (∀ x ∈ xs, x ∈ S) → ∀ bs, evalList xs bs ∈ S from
      this d.g (mem_fold d.g _ (spanLaw _)) b
    intro xs
    induction xs with
    | nil => exact fun _ _ => hs.zero
    | cons y ys ih =>
      intro hy bs
      cases bs with
      | nil => exact hs.zero
      | cons b bs =>
        have hi := ih (fun t ht => hy t (List.mem_cons_of_mem _ ht)) bs
        cases b
        · simpa [evalList] using hi
        · exact (hs.add y (hy y (by simp)) _ hi).1
  constructor
  · rintro ⟨x,hx,he⟩
    exact d.inj ((prefix_fold _ d.g).subset hx) hm he ▸ hx
  · exact fun h => ⟨_,h,rfl⟩

end
end Seven.Descent.Global
