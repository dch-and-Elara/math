import Width.WeightedTheta
import Width.Labels

open scoped Matrix BigOperators

namespace Width

variable {A S : Type*} {E : Edges A S} {n : ℕ} {s t : S}

def CutState (E : Edges A S) (n : ℕ) (s t : S) (i : ℕ) :=
  {u : S // Active E n s t i u}

noncomputable instance [Fintype S] (i : ℕ) : Fintype (CutState E n s t i) := by
  classical
  unfold CutState
  infer_instance

noncomputable def activeBlock [Fintype A] [Fintype S] (E : Edges A S) (n : ℕ) (s t : S)
    (i j : ℕ) : Matrix (CutState E n s t j) (CutState E n s t i) ℕ :=
  fun v u => block E i (j-i) v.val u.val

/-- The intermediate summation in a block factorization runs over active
    states only. A pair of nonempty factors makes its junction active. -/
theorem activeBlock_mul [Fintype A] [Fintype S] {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    activeBlock E n s t i k = activeBlock E n s t j k * activeBlock E n s t i j := by
  classical
  ext v u
  simp only [activeBlock, Matrix.mul_apply]
  rw [show k-i = (j-i)+(k-j) by omega, block_add, Nat.add_sub_of_le hij, Matrix.mul_apply]
  change (∑ w : S, _) = ∑ w : {w : S // Active E n s t j w}, _
  let f : S → ℕ := fun w => block E j (k-j) v.val w * block E i (j-i) w u.val
  change (∑ w, f w) = ∑ w : {w : S // Active E n s t j w}, f w.val
  rw [← Finset.sum_subtype ((Finset.univ : Finset S).filter (Active E n s t j)) (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro w _ hw
  have hw' : ¬ Active E n s t j w := by simpa using hw
  by_contra hnon
  change Fintype.card (Segment E j (k-j) w v.val) * Fintype.card (Segment E i (j-i) u.val w) ≠ 0 at hnon
  obtain ⟨hQ,hP⟩ := mul_ne_zero_iff.mp hnon
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hQ)
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hP)
  obtain ⟨a,ha,hA⟩ := u.property.1
  obtain ⟨b,hb,hB⟩ := v.property.2
  have h₁ : i+(j-i) = j := Nat.add_sub_of_le hij
  have h₂ : j+(k-j) = k := Nat.add_sub_of_le hjk
  have hpre := walk_append hA (q := List.ofFn p.val) (by simpa [ha] using p.property)
  have hpost := walk_append q.property (q := b) (by simpa [h₂] using hB)
  exact hw' ⟨⟨_,by simpa [ha] using h₁,hpre⟩,
    ⟨_,by simpa [← Nat.add_assoc, h₂] using hb,hpost⟩⟩

theorem activeBlock_bounded [Fintype A] [Fintype S] {r : A → A → Prop} (C : Code r E n s t)
    {i j : ℕ} (hij : i ≤ j) (u : CutState E n s t i) (v : CutState E n s t j) :
    activeBlock E n s t i j v u ≤ (Fintype.card A)^(j-i) := by
  obtain ⟨a,ha,hA⟩ := u.property.1
  obtain ⟨b,hb,hB⟩ := v.property.2
  exact block_entry_le C ha (by rwa [Nat.add_sub_of_le hij]) hA
    (by rwa [Nat.add_sub_of_le hij])

noncomputable def cutOutgoing [Fintype A] [Fintype S] (i : ℕ) (u : CutState E n s t i) :
    Finset (CutState E n s t (i+1) × A) := by
  classical
  exact Finset.univ.filter (fun p => E i u.val p.2 p.1.val)

noncomputable def blockRingHom : ℕ →+* ℝ := Nat.castRingHom ℝ

/-- A one-letter path is exactly one permissible input letter between the fixed endpoints. -/
theorem block_one_count [Fintype A] [Fintype S] (i : ℕ) (u v : S) [DecidablePred (fun a => E i u a v)] :
    block E i 1 v u = Fintype.card {a : A // E i u a v} := by
  classical
  have hpath (p : Segment E i 1 u v) : E i u (p.val 0).1 (p.val 0).2 ∧ (p.val 0).2 = v := by
    simpa [List.ofFn_succ, List.ofFn_zero, Walk] using p.property
  let equiv : Segment E i 1 u v ≃ {a : A // E i u a v} :=
    { toFun p := ⟨(p.val 0).1, Eq.mp (congrArg (E i u (p.val 0).1) (hpath p).2) (hpath p).1⟩
      invFun a := ⟨fun _ => (a.val,v), by simpa [List.ofFn_succ, List.ofFn_zero, Walk] using a.property⟩
      left_inv p := by
        apply Subtype.ext
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact Prod.ext rfl (hpath p).2.symm
      right_inv a := rfl }
  exact Fintype.card_congr equiv

/-- In the orientation of column vectors, the weighted transfer is exactly
    multiplication by the integral one-letter count matrix. -/
theorem cutOutgoing_weight [Fintype A] [Fintype S]
    (i : ℕ) (w : CutState E n s t i → ℝ) :
    transferredWeight (cutOutgoing i) w =
      (activeBlock E n s t i (i+1)).map blockRingHom *ᵥ w := by
  classical
  funext v
  simp only [transferredWeight, Matrix.mulVec, dotProduct, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [activeBlock, show i+1-i = 1 by omega, block_one_count]
  change w u * (((cutOutgoing i u).filter (fun p => p.1 = v)).card : ℝ) =
    (Fintype.card {a : A // E i u.val a v.val} : ℝ) * w u
  rw [mul_comm]
  congr 1
  let f := ((cutOutgoing i u).filter (fun p => p.1 = v))
  let e : {p // p ∈ f} ≃ {a : A // E i u.val a v.val} :=
    { toFun p := ⟨p.val.2, by
        have hp := p.property
        have hh : E i u.val p.val.2 p.val.1.val ∧ p.val.1 = v := by simpa [f, cutOutgoing] using hp
        simpa [hh.2] using hh.1⟩
      invFun a := ⟨(v,a.val),by simpa [f, cutOutgoing] using a.property⟩
      left_inv p := by
        have hp := p.property
        have h' : p.val.1 = v := (Finset.mem_filter.mp hp).2
        exact Subtype.ext (Prod.ext h'.symm rfl)
      right_inv a := rfl }
  exact_mod_cast (by simpa only [Fintype.card_coe] using (Fintype.card_congr e) :
    f.card = Fintype.card {a : A // E i u.val a v.val})

def cutGuard (r : A → A → Prop) (i : ℕ) (u v : CutState E n s t i) : Prop :=
  Guard r E s i u.val v.val

theorem cutGuard_irreflexive {r : A → A → Prop} (C : Code r E n s t)
    (hr : ∀ a, r a a) (i : ℕ) :
    ∀ u v : CutState E n s t i, cutGuard r i u v → u ≠ v := by
  rintro u v h rfl
  exact guard_no_loop C hr u.property.2 h

theorem active_step_theta [Fintype A] [Fintype S] {H : Type*} [Fintype H]
    {r : A → A → Prop} {τ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (hr : ∀ a, r a a) (C : Code r E n s t)
    (i : ℕ) (w : CutState E n s t i → ℝ) (hw : ∀ j, 0 ≤ w j) :
    weightedTheta (cutGuard r (i+1)) ((activeBlock E n s t i (i+1)).map blockRingHom *ᵥ w) ≤
      τ * weightedTheta (cutGuard r i) w := by
  rw [← cutOutgoing_weight]
  apply weighted_theta_contraction _ _ _ _ Rep hτ
    (cutGuard_irreflexive C hr i) (cutGuard_irreflexive C hr (i+1)) _ w hw
  intro u v p q hp hq hdiff hconf hab
  have h₁ : E i u.val p.2 p.1.val := by simpa [cutOutgoing] using hp
  have h₂ : E i v.val q.2 q.1.val := by simpa [cutOutgoing] using hq
  refine guard_step hr u.property.1 (hconf.imp (congrArg Subtype.val) id) h₁ h₂ hab ?_
  intro he
  have huv : u = v := Subtype.ext (Prod.mk.inj he).1
  have hpq : p = q := Prod.ext (Subtype.ext (Prod.mk.inj (Prod.mk.inj he).2).2) (Prod.mk.inj (Prod.mk.inj he).2).1
  exact hdiff.elim (fun h => h huv) (fun h => h hpq)





theorem activeBlock_self [Fintype A] [Fintype S] (i : ℕ) [DecidableEq (CutState E n s t i)] :
    activeBlock E n s t i i = 1 := by
  classical
  ext v u
  simp only [activeBlock, Nat.sub_self, block_zero, Matrix.one_apply]
  by_cases h : v = u
  · subst v; simp
  · simp [h, show v.val ≠ u.val from fun he => h (Subtype.ext he)]

theorem active_block_theta [Fintype A] [Fintype S] {H : Type*} [Fintype H]
    {r : A → A → Prop} {τ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (hr : ∀ a, r a a) (C : Code r E n s t)
    {i j : ℕ} (hij : i ≤ j) (w : CutState E n s t i → ℝ) (hw : ∀ u, 0 ≤ w u) :
    weightedTheta (cutGuard r j) ((activeBlock E n s t i j).map blockRingHom *ᵥ w) ≤
      τ^(j-i) * weightedTheta (cutGuard r i) w := by
  classical
  induction j, hij using Nat.le_induction with
  | base =>
    simpa [activeBlock_self, Matrix.map_one] using
      (le_rfl : weightedTheta (cutGuard r i) w ≤ weightedTheta (cutGuard r i) w)
  | succ j hj ih =>
    let y := (activeBlock E n s t i j).map blockRingHom *ᵥ w
    have hy : ∀ v, 0 ≤ y v := by
      intro v
      apply Finset.sum_nonneg
      intro u _
      exact mul_nonneg (Nat.cast_nonneg _) (hw u)
    rw [activeBlock_mul hj (Nat.le_succ _), Matrix.map_mul, ← Matrix.mulVec_mulVec]
    change weightedTheta (cutGuard r (j+1)) ((activeBlock E n s t j (j+1)).map blockRingHom *ᵥ y) ≤ _
    calc
      _ ≤ τ * weightedTheta (cutGuard r j) y := active_step_theta Rep hτ hr C j y hy
      _ ≤ τ * (τ^(j-i) * weightedTheta (cutGuard r i) w) := mul_le_mul_of_nonneg_left ih hτ.le
      _ = _ := by rw [show j+1-i = j-i+1 by omega, pow_succ', mul_assoc]

end Width
