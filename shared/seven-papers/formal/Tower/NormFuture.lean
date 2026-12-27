import Tower.NormLocal

namespace Seven.Tower.Norm
noncomputable section

/-- A rational unit reduces to a square already in the quadratic
residue extension. This also suffices in the inert quartic. -/
theorem quadratic_square {p : ℕ} [Fact p.Prime] (odd : Odd p)
    {F : Type} [Field F] (ι : ZMod p →+* F) (hc : Nat.card F = p^2) (x : ZMod p) :
    IsSquare (ι x) := by
  have hp : p.Prime := Fact.out
  have : Finite F := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ hp.ne_zero))
  let _ := Fintype.ofFinite F
  by_cases hx : x = 0
  · rw [hx,map_zero]; exact IsSquare.zero
  by_cases h : ringChar F = 2
  · exact FiniteField.isSquare_of_char_two h _
  rw [FiniteField.isSquare_iff h ((map_ne_zero_iff ι ι.injective).mpr hx),← Nat.card_eq_fintype_card,hc,← map_pow]
  obtain ⟨t,ht⟩ := odd
  have he : p^2/2 = (p-1)*(t+1) := by
    rw [ht,Nat.add_sub_cancel,show (2*t+1)^2 = 2*(2*t*(t+1))+1 by ring]
    omega
  rw [he,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,map_one]

/-- Lang surjectivity for Frobenius squared supplies the finite
residue trace without assuming that trace surjective. -/
theorem trace_lift {J : Type} [AddCommGroup J] (F : J →+ J)
    (lang : ∀ z, ∃ t, F (F t) - t = z) (x : J) (hx : F x = x) :
    ∃ y, F (F y) = y ∧ y + F y = x := by
  obtain ⟨t,ht⟩ := lang x
  let y := F t - t
  have hy : y + F y = x := by unfold y; rw [map_sub,← ht]; abel
  have he := congrArg F hy
  rw [map_add,hx,← hy,add_comm y] at he
  exact ⟨y,add_left_cancel he,hy⟩

namespace Local
variable (L : Local)

/-- For odd unramified reduction use the geometric special fibre.
For a future twist at an inert quartic place the two generator classes
differ by the residue class of a rational unit. -/
def Outside : Prop :=
  (∃ e : L.U ≃+ L.A × L.A, ∀ y, L.q.n y = (e y).1 + (e y).2) ∨
  (∃ (J : Type) (_ : AddCommGroup J) (F : J →+ J) (a : L.A →+ J) (u : L.U →+ J),
    (∀ z, ∃ t, F (F t)-t = z) ∧ (∀ x, F (a x) = a x) ∧
    (∀ z, F (F z) = z → z ∈ u.range) ∧
    (∀ y, a (L.q.n y) = u y + F (u y)) ∧
    (∀ x, a x = 0 → ∃ z, z+z = x)) ∨
  (∃ (E : Geometric L.q) (C : Type) (_ : AddCommGroup C)
      (k : L.A →+ C) (l : L.B →+ C) (g : C) (p : ℕ) (_ : Fact p.Prime)
      (F : Type) (_ : Field F) (ι : ZMod p →+* F) (x : ZMod p) (unit : F → C),
    Odd p ∧ Nat.card F = p^2 ∧ (∀ z, IsSquare z → unit z = 0) ∧
    (∀ a b, k a = l b ↔ E.coincide a b) ∧
    (∀ z, z ∈ k.range ↔ z = 0 ∨ z = g) ∧
    (∀ z, z ∈ l.range ↔ z = 0 ∨ z = g + unit (ι x)))

theorem outside_index (h : L.Outside) : L.idx = 1 := by
  rcases h with split|⟨J,_,F,a,u,lang,ha,hu,hc,h2⟩|⟨E,C,_,k,l,g,p,_,F,_,ι,x,unit,ho,hf,hs,hk,he,he'⟩
  · exact L.quiet_index (.inl split)
  · apply AddSubgroup.index_eq_one.mpr
    apply AddMonoidHom.range_eq_top.mpr
    intro x
    obtain ⟨z,hz,he⟩ := trace_lift F lang (a x) (ha x)
    obtain ⟨y,rfl⟩ := hu _ hz
    obtain ⟨w,hw⟩ := h2 (x-L.q.n y) (by rw [map_sub,hc,he,sub_self])
    exact ⟨L.q.i w + y,by rw [map_add,L.q.ni,hw,sub_add_cancel]⟩
  · apply L.quiet_index
    refine .inr (.inr ⟨E,C,_,k,l,hk,?_⟩)
    apply AddSubgroup.ext
    intro z
    rw [he,he',hs _ (quadratic_square ho ι hf x),add_zero]

end Local
end
#print axioms quadratic_square
#print axioms trace_lift
#print axioms Local.outside_index
end Seven.Tower.Norm
