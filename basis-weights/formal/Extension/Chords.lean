import Extension.Directions
import Extension.RankProfile
import Extension.Subspaces

open Set Submodule
open scoped BigOperators Pointwise

namespace SS3

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype ι]

private theorem chord_span_le (A : ι → Set V) (a : ι → ℕ)
    {d : (Σ i : ι, Fin (a i)) → V} (hd : LinearIndependent ℝ d)
    (hchord : ∀ j, ∃ x ∈ A j.1, ∃ y ∈ A j.1, d j = x - y) (J : Finset ι) :
    (∑ i ∈ J, a i) ≤ minkowskiDirectionRank A (J : Set ι) := by
  let embed (j : Σ i : J, Fin (a i)) : Σ i : ι, Fin (a i) := ⟨j.1, j.2⟩
  have hinj : Function.Injective embed := by
    rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ h
    have he : i = i' := congrArg Sigma.fst h
    subst i'
    have hj : j = j' := (Sigma.mk.inj_iff.mp h).2.eq
    subst j'
    rfl
  let P : Submodule ℝ V := ⨆ i ∈ (J : Set ι), vectorSpan ℝ (A i)
  have hP (j : Σ i : J, Fin (a i)) : d (embed j) ∈ P := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hchord (embed j)
    rw [hxy]
    exact (le_iSup₂ (f := fun i (_ : i ∈ (J : Set ι)) => vectorSpan ℝ (A i)) j.1
      j.1.property) (by simpa only [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hy)
  have hlin : LinearIndependent ℝ
      (fun j : Σ i : J, Fin (a i) => (⟨d (embed j), hP j⟩ : P)) :=
    (hd.comp embed hinj).codRestrict P hP
  have hdim := hlin.fintype_card_le_finrank
  simpa only [Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach, Finset.sum_attach,
    P, minkowskiDirectionRank] using hdim

private theorem exists_chords_of_mem_profileCounts (A : ι → Set V) (a : ι → ℕ)
    (ha : a ∈ profileCounts (minkowskiDirectionRank A)) :
    ∃ d : (Σ i : ι, Fin (a i)) → V, LinearIndependent ℝ d ∧
      ∀ j, ∃ x ∈ A j.1, ∃ y ∈ A j.1, d j = x - y := by
  classical
  have hbasis (i : ι) :
      ∃ b : Fin (Module.finrank ℝ (vectorSpan ℝ (A i))) → V,
        (∀ k, b k ∈ A i -ᵥ A i) ∧ span ℝ (range b) = vectorSpan ℝ (A i) := by
    obtain ⟨b, hmem, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (A i -ᵥ A i)
    exact ⟨b, hmem, hspan⟩
  choose b hb hspan using hbasis
  let E := Σ i : ι, Fin (Module.finrank ℝ (vectorSpan ℝ (A i)))
  let u (e : E) : V := b e.1 e.2
  let coord := (Module.finBasis ℝ V).equivFun
  let v (e : E) := coord.toLinearMap (u e)
  let M := colMat v
  have hR (J : Set ι) : rk M (Sigma.fst ⁻¹' J) = minkowskiDirectionRank A J := by
    have hu : u '' (Sigma.fst ⁻¹' J) = ⋃ i ∈ J, range (b i) := by
      ext x
      constructor
      · rintro ⟨⟨i, k⟩, hi, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨k, rfl⟩⟩
      · intro hx
        obtain ⟨i, hi, k, rfl⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨⟨i, k⟩, hi, rfl⟩
    change rk (colMat v) _ = _
    rw [colMat_rk]
    change Module.finrank ℝ (span ℝ ((fun e => coord.toLinearMap (u e)) ''
      (Sigma.fst ⁻¹' J))) = _
    rw [← Set.image_image (⇑coord.toLinearMap) u (Sigma.fst ⁻¹' J),
      ← Submodule.map_span, coord.finrank_map_eq, hu, Submodule.span_iUnion₂]
    exact congrArg (fun Q : Submodule ℝ V => Module.finrank ℝ Q)
      (iSup_congr fun i => iSup_congr fun _ => hspan i)
  have htotal : rank M = minkowskiDirectionRank A univ := by
    simpa only [Set.preimage_univ, rk, rank, Matroid.eRk_univ_eq] using hR univ
  have hfeasible : a ∈ groupedFeasible M Sigma.fst := profileCounts_eq htotal hR ▸ ha
  obtain ⟨B, hB, hBcounts⟩ := exists_isBase_of_mem_groupedFeasible hfeasible
  let pick (i : ι) : Fin (a i) ≃ (B.filter fun e => e.1 = i) :=
    (Finset.equivFinOfCardEq (hBcounts i)).symm
  let select (j : Σ i : ι, Fin (a i)) : E := pick j.1 j.2
  have hselect (j : Σ i : ι, Fin (a i)) : select j ∈ B ∧ (select j).1 = j.1 :=
    Finset.mem_filter.mp (pick j.1 j.2).property
  have hinj : Function.Injective select := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have he : i = i' :=
      (hselect ⟨i, j⟩).2.symm.trans ((congrArg Sigma.fst h).trans (hselect ⟨i', j'⟩).2)
    subst i'
    have hj : j = j' := (pick i).injective (Subtype.ext h)
    subst j'
    rfl
  let d := u ∘ select
  refine ⟨d, ?_, fun j => ?_⟩
  · have hbLin : LinearIndepOn ℝ v (B : Set E) := (colMat_indep_iff v _).mp hB.indep
    let toB (j : Σ i : ι, Fin (a i)) : (B : Set E) := ⟨select j, (hselect j).1⟩
    have hLin := hbLin.comp toB (fun {_ _} he => hinj (congrArg Subtype.val he))
    exact LinearIndependent.of_comp coord.toLinearMap hLin
  · have hmem : d j ∈ A (select j).1 -ᵥ A (select j).1 := hb (select j).1 (select j).2
    rw [(hselect j).2] at hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_vsub.mp hmem
    exact ⟨x, hx, y, hy, hxy.symm⟩

/-- Full-degree group counts satisfy the direction rank inequalities exactly when they can
be realized by one linearly independent family of actual chords. -/
theorem exists_independent_chords_iff_mem_profileCounts (A : ι → Set V) (a : ι → ℕ)
    (htotal : (∑ i, a i) = minkowskiDirectionRank A univ) :
    (∃ d : (Σ i : ι, Fin (a i)) → V, LinearIndependent ℝ d ∧
      ∀ j, ∃ x ∈ A j.1, ∃ y ∈ A j.1, d j = x - y) ↔
      a ∈ profileCounts (minkowskiDirectionRank A) := by
  refine ⟨?_, exists_chords_of_mem_profileCounts A a⟩
  rintro ⟨d, hd, hchord⟩
  exact ⟨htotal, chord_span_le A a hd hchord⟩

end SS3
