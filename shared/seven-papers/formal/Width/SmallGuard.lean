import Width.Lift
import Width.Labels
import Width.IntegerWord

open scoped Matrix BigOperators

namespace Width

/-- All labeled guard graphs of order at most W. Symmetry is immaterial to
    the block lift; irreflexivity suffices for the theta witnesses. -/
structure SmallGuard (W : ℕ) where
  size : Fin (W+1)
  adj : Fin size.val → Fin size.val → Bool
  noLoop : ∀ i, adj i i = false

abbrev SmallGuard.States {W : ℕ} (g : SmallGuard W) := Fin g.size.val

def SmallGuard.rel {W : ℕ} (g : SmallGuard W) (i j : g.States) : Prop := g.adj i j = true

theorem SmallGuard.ne_of_rel {W : ℕ} (g : SmallGuard W) (i j : g.States)
    (h : g.rel i j) : i ≠ j := by
  rintro rfl
  simp [SmallGuard.rel, g.noLoop] at h

instance (W : ℕ) : Nonempty (SmallGuard W) :=
  ⟨⟨⟨0,Nat.succ_pos _⟩,fun _ _ => false,fun _ => rfl⟩⟩

instance (W : ℕ) : Finite (SmallGuard W) := by
  let key : SmallGuard W → Σ s : Fin (W+1), Fin s.val → Fin s.val → Bool :=
    fun g => ⟨g.size,g.adj⟩
  apply Finite.of_injective key
  rintro ⟨d,A,h⟩ ⟨d',A',h'⟩ he
  have hs : d = d' := congrArg Sigma.fst he
  subst d'
  have hA : A = A' := eq_of_heq (Sigma.mk.inj he).2
  subst A'
  rfl

noncomputable instance (W : ℕ) : Fintype (SmallGuard W) := Fintype.ofFinite _
noncomputable instance (W : ℕ) : DecidableEq (SmallGuard W) := Classical.decEq _

abbrev GuardCoordinates (W : ℕ) := Σ g : SmallGuard W, g.States

noncomputable def smallGauge (W : ℕ) : ConeGauge (GuardCoordinates W) :=
  liftedGauge SmallGuard.rel SmallGuard.ne_of_rel

theorem theta_relabel {S T : Type*} [Fintype S] [Fintype T]
    (Q : S → S → Prop) (Q' : T → T → Prop) (e : S ≃ T)
    (he : ∀ i j, Q' (e i) (e j) ↔ Q i j) (x : S → ℝ) :
    weightedTheta Q' (x ∘ e.symm) = weightedTheta Q x := by
  unfold weightedTheta
  congr 1
  ext a
  constructor
  · rintro ⟨d,h,v,hh,hv,ho,hr⟩
    refine ⟨d,h,v ∘ e,hh,fun j => hv (e j),fun i j hij => ho _ _ ((he i j).mpr hij),?_⟩
    rw [hr]
    simpa [Function.comp_def] using (e.sum_comp (fun j => (x ∘ e.symm) j * (h ⬝ᵥ v j)^2)).symm
  · rintro ⟨d,h,v,hh,hv,ho,hr⟩
    refine ⟨d,h,v ∘ e.symm,hh,fun j => hv (e.symm j),fun i j hij => ho _ _ ?_,?_⟩
    · rw [← he]
      simpa only [Equiv.apply_symm_apply] using hij
    · rw [hr]
      exact e.symm.sum_comp (fun j => x j * (h ⬝ᵥ v j)^2) |>.symm

theorem W_relabel {S T : Type*} [Fintype S] [Fintype T]
    (Q : S → S → Prop) (Q' : T → T → Prop) (e : S ≃ T)
    (he : ∀ i j, Q' (e i) (e j) ↔ Q i j) (x : S → ℝ) :
    ThetaGauge.W Q' (x ∘ e.symm) = ThetaGauge.W Q x :=
  theta_relabel Q Q' e he (fun i => |x i|)

theorem mulVec_relabel {S T S' T' R : Type*} [Fintype S] [Fintype S'] [Semiring R]
    (M : Matrix T S R) (e : S ≃ S') (f : T ≃ T') (x : S → R) :
    (fun i j => M (f.symm i) (e.symm j) : Matrix T' S' R) *ᵥ (x ∘ e.symm) =
      (M *ᵥ x) ∘ f.symm := by
  funext i
  exact e.symm.sum_comp (fun j => M (f.symm i) j * x j)

section Cut

variable {A S : Type*} [Fintype A] [Fintype S] {E : Edges A S} {n : ℕ} {s t : S}
    {r : A → A → Prop} (C : Code r E n s t) (hr : ∀ a, r a a)

noncomputable def smallGuardOf (i W : ℕ) (hw : Fintype.card (CutState E n s t i) ≤ W) :
    SmallGuard W := by
  classical
  let e := Fintype.equivFin (CutState E n s t i)
  exact ⟨⟨_,Nat.lt_succ_of_le hw⟩,fun j k => decide (cutGuard r i (e.symm j) (e.symm k)),
    fun j => decide_eq_false (fun hj => cutGuard_irreflexive C hr i _ _ hj rfl)⟩

noncomputable def cutIso (i W : ℕ) (hw : Fintype.card (CutState E n s t i) ≤ W) :
    CutState E n s t i ≃ (smallGuardOf C hr i W hw).States :=
  Fintype.equivFin _

theorem cutIso_rel (i W : ℕ) (hw : Fintype.card (CutState E n s t i) ≤ W)
    (u v : CutState E n s t i) :
    (smallGuardOf C hr i W hw).rel (cutIso C hr i W hw u) (cutIso C hr i W hw v) ↔
      cutGuard r i u v := by
  classical
  let e := Fintype.equivFin (CutState E n s t i)
  change decide (cutGuard r i (e.symm (e u)) (e.symm (e v))) = true ↔ cutGuard r i u v
  simp

noncomputable def smallWord {i j W : ℕ} (hij : i < j)
    (hi : Fintype.card (CutState E n s t i) ≤ W)
    (hj : Fintype.card (CutState E n s t j) ≤ W) :
    GapLabel (Fintype.card A) (GuardCoordinates W) where
  length := j-i
  positive := Nat.sub_pos_of_lt hij
  entries := liftBlock (g := smallGuardOf C hr i W hi) (h := smallGuardOf C hr j W hj)
    (fun v u => activeBlock E n s t i j ((cutIso C hr j W hj).symm v) ((cutIso C hr i W hi).symm u))
  bounded a b := by
    simp only [liftBlock]
    split
    · split
      · apply activeBlock_bounded C hij.le
      · simp
    · simp

theorem smallWord_contract {H : Type*} [Fintype H] {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ)
    {i j W : ℕ} (hij : i < j)
    (hi : Fintype.card (CutState E n s t i) ≤ W)
    (hj : Fintype.card (CutState E n s t j) ≤ W)
    (w : GuardCoordinates W → ℝ) (hw : ∀ u, 0 ≤ w u) :
    (smallGauge W).V ((smallWord C hr hij hi hj).normalized τ *ᵥ w) ≤ (smallGauge W).V w := by
  classical
  let g := smallGuardOf C hr i W hi
  let h := smallGuardOf C hr j W hj
  let e := cutIso C hr i W hi
  let f := cutIso C hr j W hj
  let M : Matrix h.States g.States ℝ := fun v u =>
    ((activeBlock E n s t i j).map blockRingHom) (f.symm v) (e.symm u)
  have hscale : (smallWord C hr hij hi hj).normalized τ = (τ^(j-i))⁻¹ • liftBlock M := by
    ext a b
    simp only [GapLabel.normalized, smallWord, Matrix.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
    congr 1
    exact congrFun (congrFun (liftBlock_map blockRingHom _) a) b
  have hcontra : ∀ x : g.States → ℝ, (∀ k, 0 ≤ x k) →
      ThetaGauge.W h.rel (M *ᵥ x) ≤ τ^(j-i) * ThetaGauge.W g.rel x := by
    intro x hx
    let z : CutState E n s t i → ℝ := x ∘ e
    have hz : ∀ u, 0 ≤ z u := fun u => hx (e u)
    have heq : z ∘ e.symm = x := by funext u; simp [z, Function.comp_def]
    have hk := active_block_theta Rep hτ hr C hij.le z hz
    have hzn : 0 ≤ (activeBlock E n s t i j).map blockRingHom *ᵥ z := by
      intro v
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (Nat.cast_nonneg _) (hz u))
    rw [← ThetaGauge.W_of_nonneg (cutGuard r j) hzn, ← ThetaGauge.W_of_nonneg (cutGuard r i) hz] at hk
    rw [← heq, mulVec_relabel, W_relabel _ _ f (cutIso_rel C hr j W hj),
      W_relabel _ _ e (cutIso_rel C hr i W hi)]
    exact hk
  rw [hscale, Matrix.smul_mulVec, (smallGauge W).hom _ _
    (inv_nonneg.mpr (pow_nonneg hτ.le _))
    (nonnegative_mulVec _ (fun a b => by
      simp only [liftBlock]
      split <;> try simp
      split <;> try simp
      exact Nat.cast_nonneg _) w hw)]
  have hc := liftedGauge_contract SmallGuard.rel SmallGuard.ne_of_rel (pow_nonneg hτ.le (j-i))
    M (fun _ _ => Nat.cast_nonneg _) hcontra w hw
  simpa only [smallGauge, ← mul_assoc, inv_mul_cancel₀ (pow_pos hτ _).ne', one_mul] using
    mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr (pow_nonneg hτ.le (j-i)))

end Cut

end Width




