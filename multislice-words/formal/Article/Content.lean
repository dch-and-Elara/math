import Article.Placement

namespace Multislice
open Finset
open scoped Classical
noncomputable section
variable {I B P G : Type} [Fintype P] [AddCommGroup G] {R : Finset I}
    {μ : P → ℕ} {S : Finset (Word I B)} {f : Word I B → G}

theorem table_witness {c : I → ℕ} {x y : Word I B}
    (h : table R c y = table R c x) {i} (hi : i∈R) :
    ∃ j ∈ R, c j=c i ∧ x j=y i := by
  have e := congrFun (congrFun h (c i)) (y i)
  have t : 0 < table R c y (c i) (y i) := by
    rw [table,sum_boole,Nat.cast_id]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl,rfl⟩⟩
  rw [e,table,sum_boole,Nat.cast_id] at t
  obtain ⟨j,hj⟩ := card_pos.mp t
  exact ⟨j,mem_filter.mp hj⟩

theorem Valid.fits [Fintype B] (w : Valid R μ S f) {x} (hx : x∈S) : Fits R x μ := by
  intro T
  let c := fun i => Compress.tag B (x i)
  have e : R.filter (fun i => c i ∈ T.image (Compress.tag B)) = uses R x T := by
    ext i
    simp [c,uses,(Compress.inj_tag B).eq_iff]
  by_contra! h
  have u : Forbidden R μ c := ⟨_,by rw [e,card_image_of_injective _ (Compress.inj_tag B)];exact h⟩
  have g := w.check _ u x
  have one : S.filter (fun y => table R c y = table R c x) = {x} := by
    ext y
    rw [mem_filter,mem_singleton]
    refine ⟨fun p => ?_,by rintro rfl;exact ⟨hx,rfl⟩⟩
    funext i
    by_cases hi : i ∈ R
    · obtain ⟨j,_,a,b⟩ := table_witness p.2 hi
      exact b.symm.trans (Compress.inj_tag B a)
    exact w.const _ p.1 _ hx _ hi
  rw [one,sum_singleton] at g
  exact w.nz x hx g

theorem global_place [Fintype I] {x : Word I B} (feas : Fits univ x μ)
    (le : Fintype.card I = size μ) : ∃ b : I → P, Placement univ x μ b := by
  cases isEmpty_or_nonempty P with
  | inr h => exact place feas (by simpa using le)
  | inl h =>
    have l : Fintype.card I = 0 := by simpa [size] using le
    let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp l
    exact ⟨isEmptyElim,fun u => isEmptyElim u,fun i => isEmptyElim i⟩

end
end Multislice
