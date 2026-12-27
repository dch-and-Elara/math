import Tower.Plane

namespace Seven.Tower.Plane
variable {A B P : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup P]

/-- Turn a bound on the exponent into a cyclic homomorphism. -/
def cyclic {m : ℕ} [NeZero m] (x : A) (h : m • x = 0) : ZMod m →+ A where
  toFun i := i.val • x
  map_zero' := by simp
  map_add' i j := by
    rw [ZMod.val_add,← add_smul]
    have e (n : ℕ) : (n%m) • x = n • x := by
      calc
        _ = (n%m + m*(n/m)) • x := by
          rw [add_smul,mul_comm m,mul_smul,h,smul_zero,add_zero]
        _ = _ := by rw [Nat.mod_add_div]
    exact e _

namespace Cross
variable (C : Cross B P) [Fintype (Two B)]

/-- An image not containing both labels is isotropic. Adjointness and
injectivity of the dual rule out that possibility. -/
lemma onto (hc : Fintype.card (Two B) = 4) (hb : ∀ b : B, (2:ℕ) • b = 0)
    (f : A →+ B) (g : B →+ A) (gi : Function.Injective g)
    (pairA : A →+ A →+ P) (sep : ∀ a, (∀ t, pairA a t = 0) → a = 0)
    (adj : ∀ b t, C.pair b (f t) = pairA (g b) t) :
    Function.Surjective f := by
  have detect (b : B) (h : ∀ t, C.pair b (f t) = 0) : b = 0 := by
    apply gi
    rw [map_zero]
    exact sep _ (fun t => (adj b t).symm.trans (h t))
  have x0 : C.x ≠ 0 := fun e => C.entry (by rw [e,map_zero]; rfl)
  have y0 : C.y ≠ 0 := fun e => C.entry (by rw [e,map_zero])
  have z0 : C.x+C.y ≠ 0 := by
    intro e
    have h := congrArg (fun b => C.pair b C.y) e
    simp [C.alt,C.entry] at h
  let H := f.range
  have one (b : B) (e : b ≠ 0) : ∃ c ∈ H, c ≠ 0 ∧ c ≠ b := by
    by_contra! h
    apply e
    apply detect
    intro t
    by_cases he : f t = 0
    · rw [he,map_zero]
    · rw [h _ ⟨t,rfl⟩ he,C.alt]
  have hx : C.x ∈ H := by
    by_contra out
    obtain ⟨u,hu,un,uy⟩ := one C.y y0
    obtain ⟨v,hv,vn,vz⟩ := one (C.x+C.y) z0
    have eu : u = C.x+C.y := by
      rcases C.full hc u (hb u) with h|h|h|h <;> first | exact h | contradiction | exact (out (h ▸ hu)).elim
    have ev : v = C.y := by
      rcases C.full hc v (hb v) with h|h|h|h <;> first | exact h | contradiction | exact (out (h ▸ hv)).elim
    rw [eu] at hu
    rw [ev] at hv
    exact out (by simpa using H.sub_mem hu hv)
  have hy : C.y ∈ H := by
    obtain ⟨u,hu,un,ux⟩ := one C.x x0
    rcases C.full hc u (hb u) with h|h|h|h
    · contradiction
    · contradiction
    · exact h ▸ hu
    · rw [h] at hu
      rw [add_comm] at hu
      simpa using H.sub_mem hu hx
  intro b
  change b ∈ H
  rcases C.full hc b (hb b) with rfl|rfl|rfl|rfl
  · exact H.zero_mem
  · exact hx
  · exact hy
  · exact H.add_mem hx hy

variable [Fintype (Two A)]

theorem group_four {r : ℕ} (ha : KummerCount A r 8) (hb : KummerCount B r 8)
    (primary : ∀ b : B, ∃ n : ℕ, (2^n : ℕ) • b = 0)
    (f : A →+ B) (g : B →+ A) (gi : Function.Injective g)
    (dual : ∀ a, g (f a) = (2:ℕ) • a)
    (pairA : A →+ A →+ P) (sep : ∀ a, (∀ t, pairA a t = 0) → a = 0)
    (adj : ∀ b t, C.pair b (f t) = pairA (g b) t) :
    r=0 ∧ Nat.card A = 16 ∧ Nonempty ((ZMod 4 × ZMod 4) ≃+ A) := by
  obtain ⟨hr,hb2,hB⟩ := C.neighbor hb primary
  have hc := (C.count hb).2
  have onto := C.onto hc hb2 f g gi pairA sep adj
  have kill (a : A) : (4:ℕ) • a = 0 := by
    rw [show (4:ℕ)=2*2 by decide,mul_smul,← dual a,← map_nsmul,hb2,map_zero]
  have hcard : Fintype.card (Two A) = 4 := by
    unfold KummerCount at ha
    rw [hr] at ha
    norm_num at ha
    omega
  have eq (a : A) : a ∈ f.ker ↔ (2:ℕ) • a = 0 := by
    rw [← dual,AddMonoidHom.mem_ker,← map_zero g,gi.eq_iff]
  have hker : Nat.card f.ker = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight eq : f.ker ≃ Two A),Nat.card_eq_fintype_card,hcard]
  have cardA : Nat.card A = 16 := by
    rw [← AddSubgroup.card_ker_mul_card_of_surjective onto,hker,hB]
  obtain ⟨x,hx⟩ := onto C.x
  obtain ⟨y,hy⟩ := onto C.y
  let L := (cyclic x (kill x)).coprod (cyclic y (kill y))
  have hsurj : Function.Surjective (f.comp L) := by
    have x1 : f (L (1,0)) = C.x := by simp [L,cyclic,AddMonoidHom.coprod_apply,hx,show (1:ZMod 4).val=1 by decide]
    have y1 : f (L (0,1)) = C.y := by simp [L,cyclic,AddMonoidHom.coprod_apply,hy,show (1:ZMod 4).val=1 by decide]
    intro b
    rcases C.full hc b (hb2 b) with rfl|rfl|rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨(1,0),x1⟩
    · exact ⟨(0,1),y1⟩
    · exact ⟨(1,0)+(0,1),by rw [map_add]; exact congrArg₂ (· + ·) x1 y1⟩
  have full : Function.Surjective L := by
    let embed : B → Two A := fun b => ⟨g b,by rw [← map_nsmul,hb2,map_zero]⟩
    have sur := ((Nat.bijective_iff_injective_and_card embed).mpr
      ⟨fun _ _ e => gi (congrArg Subtype.val e),by rw [hB,Nat.card_eq_fintype_card,hcard]⟩).2
    intro a
    obtain ⟨u,hu⟩ := hsurj (f a)
    change f (L u) = f a at hu
    have e : (2:ℕ) • (a-L u) = 0 := by rw [← dual,map_sub,hu,sub_self,map_zero]
    obtain ⟨b,hb'⟩ := sur ⟨_,e⟩
    have eg : g b = a-L u := congrArg Subtype.val hb'
    obtain ⟨v,hv⟩ := hsurj b
    change f (L v) = b at hv
    exact ⟨(2:ℕ) • v + u, by rw [map_add,map_nsmul,← dual,hv,eg,sub_add_cancel]⟩
  exact ⟨hr,cardA,⟨AddEquiv.ofBijective L ((Nat.bijective_iff_surjective_and_card L).mpr
    ⟨full,by rw [Nat.card_prod,Nat.card_zmod,cardA]⟩)⟩⟩

end Cross
#print axioms Cross.group_four
end Seven.Tower.Plane
