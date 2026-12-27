import Width.Model
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul

namespace Width

variable {A S : Type*}

def Segment (E : Edges A S) (i m : ℕ) (s t : S) :=
  {p : Fin m → A × S // Walk E i s (List.ofFn p) t}

noncomputable instance [Fintype A] [Fintype S] (E : Edges A S) (i m : ℕ)
    (s t : S) : Fintype (Segment E i m s t) := by
  classical
  unfold Segment
  infer_instance

/-- Block matrices act on column vectors. -/
noncomputable def block [Fintype A] [Fintype S] (E : Edges A S) (i m : ℕ) :
    Matrix S S ℕ := fun t s => Fintype.card (Segment E i m s t)

theorem block_entry_le [Fintype A] [Fintype S] {r : A → A → Prop}
    {E : Edges A S} {n i m : ℕ} {s t u v : S}
    (C : Code r E n s t) {a b : Path A S}
    (ha : a.length = i) (hb : i+m+b.length = n)
    (hA : Walk E 0 s a u) (hB : Walk E (i+m) v b t) :
    block E i m v u ≤ (Fintype.card A)^m := by
  let read : Segment E i m u v → (Fin m → A) := fun p j => (p.val j).1
  have hinj : Function.Injective read := by
    intro p q hpq
    apply Subtype.ext
    apply List.ofFn_injective
    refine block_word_injective C ha hb hA hB (by simp) (by simp) p.property q.property ?_
    simpa only [word, List.map_ofFn, read, Function.comp_def] using congrArg List.ofFn hpq
  simpa [block, Fintype.card_fun] using Fintype.card_le_of_injective read hinj

/-- A split path determines its intermediate state even in a nondeterministic
    trellis, because the targets are part of the path data. -/
noncomputable def segmentSplit (E : Edges A S) (i m k : ℕ) (s t : S) :
    (Σ u : S, Segment E i m s u × Segment E (i+m) k u t) ≃ Segment E i (m+k) s t :=
  Equiv.ofBijective
    (fun p => ⟨Fin.append p.2.1.val p.2.2.val, by
      rw [List.ofFn_fin_append]
      apply walk_append p.2.1.property
      simpa using p.2.2.property⟩) (by
    constructor
    · rintro ⟨u,p,q⟩ ⟨v,p',q'⟩ h
      have hfun : Fin.append p.val q.val = Fin.append p'.val q'.val := congrArg Subtype.val h
      have hl : p.val = p'.val := by
        funext j
        simpa using congrFun hfun (Fin.castAdd k j)
      have hr : q.val = q'.val := by
        funext j
        simpa using congrFun hfun (Fin.natAdd m j)
      have hv : Walk E i s (List.ofFn p.val) v := by rw [hl]; exact p'.property
      have huv := walk_end_unique p.property hv
      subst v
      have hp : p = p' := Subtype.ext hl
      have hq : q = q' := Subtype.ext hr
      subst p'
      subst q'
      rfl
    · intro p
      let l : Fin m → A × S := fun j => p.val (Fin.castAdd k j)
      let r : Fin k → A × S := fun j => p.val (Fin.natAdd m j)
      have heq : Fin.append l r = p.val := by
        funext j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [l, Fin.append_left]
        · simp [r, Fin.append_right]
      have hw := p.property
      rw [← heq, List.ofFn_fin_append] at hw
      obtain ⟨u, hl, hr⟩ := walk_split hw
      exact ⟨⟨u, ⟨l, hl⟩, ⟨r, by simpa using hr⟩⟩, Subtype.ext heq⟩)

theorem block_add [Fintype A] [Fintype S] (E : Edges A S) (i m k : ℕ) :
    block E i (m+k) = block E (i+m) k * block E i m := by
  ext t s
  rw [Matrix.mul_apply]
  simp only [block]
  rw [← Fintype.card_congr (segmentSplit E i m k s t), Fintype.card_sigma]
  simp only [Fintype.card_prod, mul_comm]

theorem block_zero [Fintype A] [Fintype S] [DecidableEq S] (E : Edges A S) (i : ℕ) :
    block E i 0 = 1 := by
  ext t s
  rw [Matrix.one_apply]
  classical
  let e : Segment E i 0 s t ≃ PLift (s = t) :=
    { toFun := fun p => ⟨by simpa [Walk, List.ofFn_zero] using p.property⟩
      invFun := fun h => ⟨Fin.elim0, by simpa [Walk, List.ofFn_zero] using h.down⟩
      left_inv := fun p => Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun h => Subsingleton.elim _ _ }
  rw [block, Fintype.card_congr e]
  by_cases h : s = t
  · subst t
    let : Unique (PLift (s = s)) := { default := ⟨rfl⟩, uniq := fun _ => Subsingleton.elim _ _ }
    simp
  · let : IsEmpty (PLift (s = t)) := ⟨fun x => h x.down⟩
    simp [h, Ne.symm h]

/-- Reverse-ordered product of the exact block matrices between successive cuts.
    Only the selected boundary times enter this product. -/
noncomputable def cutProduct [Fintype A] [Fintype S] [DecidableEq S]
    (E : Edges A S) (c : ℕ → ℕ) : ℕ → Matrix S S ℕ
  | 0 => 1
  | k+1 => block E (c k) (c (k+1) - c k) * cutProduct E c k

theorem cutProduct_eq_block [Fintype A] [Fintype S] [DecidableEq S]
    (E : Edges A S) (c : ℕ → ℕ) (k : ℕ) (hc : ∀ j < k, c j ≤ c (j+1)) :
    cutProduct E c k = block E (c 0) (c k - c 0) := by
  have h₀ : ∀ j ≤ k, c 0 ≤ c j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (hc j (by omega))
  induction k with
  | zero => simp [cutProduct, block_zero]
  | succ k ih =>
    rw [cutProduct, ih (fun j hj => hc j (by omega)) (fun j hj => h₀ j (by omega))]
    have h₁ := h₀ k (by omega)
    have h₂ := hc k (by omega)
    conv_rhs =>
      rw [show c (k+1)-c 0 = (c k-c 0)+(c (k+1)-c k) by omega, block_add,
        show c 0 + (c k-c 0) = c k by omega]

end Width

