import Tower.RationalExact

namespace Seven.Tower
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Tower.Norm Packets
noncomputable section

namespace RationalExact
variable {A B P : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup P]
  {r : ℕ} (E : RationalExact A r) (N : RationalExact B r)

include N in
theorem primary (y : B) : ∃ k : ℕ, (2^k : ℕ) • y = 0 := by
  obtain ⟨x,rfl⟩ := N.identify.surjective y
  obtain ⟨k,hk⟩ := x.property.2
  exact ⟨k,by rw [← map_nsmul,show (2^k : ℕ) • x = 0 from Subtype.ext hk,map_zero]⟩

lemma injective_of_labels [Fintype (Two B)] (h : KummerCount B r 8)
    (C : Plane.Cross B P) (g : B →+ A)
    (primaryB : ∀ y : B, ∃ k : ℕ, (2^k : ℕ) • y = 0)
    (hx : g C.x ≠ 0) (hy : g C.y ≠ 0) (hz : g (C.x+C.y) ≠ 0) :
    Function.Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x he
  rcases C.full (C.count h).2 x ((C.neighbor h primaryB).2.1 x) with e|e|e|e
  · exact e
  · exact (hx (e ▸ he)).elim
  · exact (hy (e ▸ he)).elim
  · exact (hz (e ▸ he)).elim

lemma j_mem (a b : Bool) : oldJ a b ∈ allRuns := by
  cases a <;> cases b <;> first
    | exact .head _
    | exact .tail _ (.head _)
    | exact .tail _ (.tail _ (.head _))
    | exact .tail _ (.tail _ (.tail _ (.head _)))

lemma b_mem (a b : Bool) : oldB a b ∈ allRuns := by
  cases a <;> cases b <;> first
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))

theorem seed (a b : Bool)
    (U : DescentMaps E.loc E.δ (oldJ a b)) (V : DescentMaps N.loc N.δ (oldB a b))
    (f : A →+ B) (g : B →+ A) (gf : ∀ x, g (f x) = (2:ℕ) • x)
    (entry : (a || b) = true →
      ∃ (T : Type) (_ : AddCommGroup T) (C : Plane.Cross B T) (q : A →+ A →+ T),
        g C.x ≠ 0 ∧ g C.y ≠ 0 ∧ g (C.x+C.y) ≠ 0 ∧
        (∀ x, (∀ y, q x y = 0) → x = 0) ∧ (∀ y x, C.pair y (f x) = q (g y) x)) :
    Norm.Descent A ∅ a b r := by
  obtain ⟨fa,ha⟩ := E.archive _ (j_mem a b) U
  obtain ⟨fb,hb⟩ := N.archive _ (b_mem a b) V
  refine ⟨fa,B,_,fb,f,g,N.primary,gf,?_⟩
  rw [ite_eq_left rfl]
  refine ⟨ha,hb,?_⟩
  intro e
  obtain ⟨T,t,C,q,hx,hy,hz,hq,had⟩ := entry e
  rw [(old_counts a b).2,ite_eq_left e] at hb
  exact ⟨injective_of_labels hb C g N.primary hx hy hz, T,t,C,q,hq,had⟩

theorem nonempty {s : Finset ℕ} (hs : s ≠ ∅) (a b : Bool)
    (f : A →+ B) (g : B →+ A) (gf : ∀ x, g (f x) = (2:ℕ) • x)
    {X Y : Type} (good : X → Bool → Prop) (old : Y → Bool → Bool → Prop)
    (p q : Y → Bool) (w : Bool → Y)
    (seedJ : Nat.card (JBase good) = Matrix.ways (packetColumns a b).1 0)
    (seedB : Nat.card (BBase old p q) = Matrix.ways (packetColumns a b).2.1 0)
    (hw : Function.Injective w)
    (hands : ∀ i, old (w i) false false ∧ p (w i) = false ∧ q (w i) = false)
    (e : E.Sel ≃ JRows good (s.card-1)) (d : N.Sel ≃ BRows old p q (s.card-1)) :
    Norm.Descent A s a b r := by
  have h0 := seedB.trans (packet_counts a b).2
  have fa := E.finite (by
    rw [Nat.card_congr e,count_J,seedJ,(packet_counts a b).1]; positivity)
  have fb := N.finite (by
    rw [Nat.card_congr d,Nat.card_congr (reduceB old p q _ (zero_seed old p q h0 w hw hands)),h0]
    decide)
  let _ := Fintype.ofFinite (Two A)
  let _ := Fintype.ofFinite (Two B)
  refine ⟨inferInstance,B,_,inferInstance,f,g,N.primary,gf,?_⟩
  rw [ite_eq_right hs]
  exact ⟨X,Y,good,old,p,q,w,seedJ,seedB,hw,hands,E.count e,N.count d⟩

end RationalExact
end
#print axioms RationalExact.seed
#print axioms RationalExact.nonempty
end Seven.Tower
