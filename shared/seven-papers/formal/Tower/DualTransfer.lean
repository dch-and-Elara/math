import Tower.DualKernel
import Tower.DualSigns
import Tower.DescentBridge

namespace Seven.Tower.Dual
open Seven.Descent Seven.Descent.Global Seven.Tower.Pairing
noncomputable section
variable {A B T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
  {r : ℕ} (J : RationalExact A r) (N : RationalExact B r)

/-- Maps of the two Kummer sequences. The last field is naturality for
corestriction to the quadratic field, its two automorphisms and restriction.
Neither the switch bit nor the values on the two divisor classes are given. -/
structure SequenceMap (g : B →+ A) where
  j : J.H ≃+ Additive (Sq E)
  b : N.H ≃+ Additive (Sq F)
  geom : Signs →+ Signs
  ker : ∀ v, geom v = 0 ↔ sums v = 0
  im : ∀ v, sums (geom v) = 0
  gal : geom i2 = (geom i1).swap
  natural : ∀ c : Bool, (∀ v, geom v = diag (switch c (sums v))) →
    ∀ (t : F) (a : B), inc N a = N.δ (b.symm (Additive.ofMul (cl t))) →
      inc J (g a) = push J j (Additive.ofMul (cl (image c t)))

theorem detected (s : PairSeed) (C : Plane.Cross B T) (g : B →+ A)
    (M : SequenceMap J N g)
    (hw : push J M.j (Additive.ofMul (cl (point (-s.twist)))) = 0)
    (hl : inc N C.x = N.δ (M.b.symm (Additive.ofMul (cl (label s.left)))))
    (hr : inc N C.y = N.δ (M.b.symm (Additive.ofMul (cl (label s.right)))))
    [Fintype (Two B)] (cnt : KummerCount B r 8) :
    g C.x ≠ 0 ∧ g C.y ≠ 0 ∧ g (C.x+C.y) ≠ 0 := by
  obtain ⟨c,hc⟩ := richelot M.geom M.ker M.im M.gal
  exact labelled J M.j (C.count cnt).1 s c (by cases s <;> decide +kernel) hw C g
    (M.natural c hc _ _ hl) (M.natural c hc _ _ hr)

theorem finite_source [Finite (Two A)] [Finite B] (f : A →+ B) (g : B →+ A)
    (gf : ∀ x, g (f x) = (2:ℕ) • x) : Finite A := by
  let h : f.ker → Two A := fun x => ⟨x.val,by
    rw [← gf,show f x.val = 0 from x.property,map_zero]⟩
  have : Finite f.ker := Finite.of_injective h (fun _ _ he => Subtype.ext (congrArg (fun x : Two A => x.val) he))
  have : Finite (A ⧸ f.ker) := Finite.of_equiv f.range
    (QuotientAddGroup.quotientKerEquivRange f).toEquiv.symm
  apply Nat.finite_of_card_ne_zero
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

def initial (a b : Bool) : PairSeed :=
  if a then (if b then .positive85121 else .minus79) else .common85121

theorem twist (a b : Bool) (h : (a || b) = true) :
    (initial a b).twist = (Norm.oldJ a b).twist ∧
    (initial a b).twist = (Norm.oldB a b).twist := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

theorem descent (a b : Bool)
    (U : DescentMaps J.loc J.δ (Norm.oldJ a b)) (V : DescentMaps N.loc N.δ (Norm.oldB a b))
    (f : A →+ B) (g : B →+ A) (gf : ∀ x, g (f x) = (2:ℕ) • x)
    (datum : (a || b) = true → let s := initial a b
      ∃ (M : SequenceMap J N g) (P : Type) (_ : AddCommGroup P)
        (C : Plane.Cross B P) (q : A →+ A →+ P),
        push J M.j (Additive.ofMul (cl (point (-s.twist)))) = 0 ∧
        inc N C.x = N.δ (M.b.symm (Additive.ofMul (cl (label s.left)))) ∧
        inc N C.y = N.δ (M.b.symm (Additive.ofMul (cl (label s.right)))) ∧
        (Finite A → ∀ x, (∀ y, q x y = 0) → x = 0) ∧ (∀ y x, C.pair y (f x) = q (g y) x)) :
    Norm.Descent A ∅ a b r := by
  apply J.seed N a b U V f g gf
  intro h
  obtain ⟨M,P,p,C,q,hw,hl,hr,sep,adj⟩ := datum h
  obtain ⟨fa,_⟩ := J.archive _ (RationalExact.j_mem a b) U
  obtain ⟨fb,hb⟩ := N.archive _ (RationalExact.b_mem a b) V
  rw [(Norm.old_counts a b).2,ite_eq_left h] at hb
  have := Nat.finite_of_card_ne_zero ((C.neighbor hb N.primary).2.2.trans_ne (by decide))
  obtain ⟨hx,hy,hz⟩ := detected J N _ C g M hw hl hr hb
  exact ⟨P,p,C,q,hx,hy,hz,sep (finite_source f g gf),adj⟩

end
#print axioms descent
end Seven.Tower.Dual
