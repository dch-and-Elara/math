import Tower.PairingVanishing

/-! Moving a divisor by a nonvanishing section and cancelling any common
vertical factor in evaluation on a divisor of degree zero. -/
namespace Seven.Tower.Pairing

open scoped BigOperators

section Move
variable {F S : Type*} [Field F] [AddCommGroup S] [Module F S]
variable {Z : Type*} {L : Z → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module F (L i)] [∀ i, Nontrivial (L i)]

/-- For a finite forbidden reduction subscheme, surjectivity of the
restriction of sections lets one choose a simultaneous nonvanishing section.
The line-bundle application uses sufficiently high twist by infinity. -/
theorem nonvanishing_section (restrict : S →ₗ[F] (∀ i, L i))
    (h : Function.Surjective restrict) : ∃ s : S, ∀ i, restrict s i ≠ 0 := by
  classical
  let targets (i : Z) : L i := Classical.choose (exists_ne (0 : L i))
  obtain ⟨s,hs⟩ := h targets
  exact ⟨s,fun i => by rw [hs]; exact Classical.choose_spec (exists_ne (0 : L i))⟩

end Move

section Reduction
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- After solving the coboundary equation in the residue group, lift the
solution through the formal kernel, where doubling is bijective at odd
residue characteristic. -/
theorem lift_involutive_coboundary (red : A →+ B) (s : A ≃+ A) (t : B ≃+ B)
    (hs : Function.Involutive s) (hred : ∀ x, red (s x) = t (red x))
    (h2surj : ∀ x ∈ red.ker, ∃ y ∈ red.ker, (2:ℕ) • y = x)
    (h2inj : ∀ x ∈ red.ker, (2:ℕ) • x = 0 → x = 0)
    (D E : A) (hD : s D = -D) (hE : t (red E) - red E = red D) :
    ∃ F : A, s F - F = D := by
  let Δ := D - (s E - E)
  have hΔ : Δ ∈ red.ker := by
    change red (D - (s E - E)) = 0
    rw [map_sub,map_sub,hred,hE,sub_self]
  have hsΔ : s Δ = -Δ := by
    dsimp [Δ]
    rw [map_sub,map_sub,hs,hD]
    abel
  obtain ⟨y,hy,h2y⟩ := h2surj Δ hΔ
  have hy0 : red y = 0 := hy
  have hsY : s y + y ∈ red.ker := by
    change red (s y+y) = 0
    rw [map_add,hred,hy0,map_zero,zero_add]
  have hy2 : (2:ℕ) • (s y+y) = 0 := by rw [smul_add,← map_nsmul,h2y,hsΔ,neg_add_cancel]
  have he : s y + y = 0 := h2inj _ hsY hy2
  refine ⟨E-y,?_⟩
  rw [map_sub,eq_neg_of_add_eq_zero_left he]
  change (2:ℕ) • y = D - (s E - E) at h2y
  rw [two_nsmul] at h2y
  calc
    _ = (s E-E)+(y+y) := by abel
    _ = D := by rw [h2y]; abel

end Reduction

section Evaluate
variable {Pts : Type*} {U G : Type*} [CommGroup U] [CommGroup G]

/-- If at every point of a degree-zero divisor a principal function has
the same vertical factor, it cancels in the evaluation. -/
theorem evaluation_vertical_cancel (pts : Finset Pts) (deg : Pts → ℤ)
    (f v : Pts → G) (c : G) (h : ∀ i ∈ pts, f i = c*v i)
    (hdeg : ∑ i ∈ pts, deg i = 0) :
    ∏ i ∈ pts, f i ^ deg i = ∏ i ∈ pts, v i ^ deg i := by
  have hp (s : Finset Pts) : ∏ i ∈ s, c ^ deg i = c ^ (∑ i ∈ s, deg i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
  calc
    _ = ∏ i ∈ pts, (c*v i) ^ deg i := Finset.prod_congr rfl (fun i hi => by rw [h i hi])
    _ = (∏ i ∈ pts, c ^ deg i) * (∏ i ∈ pts, v i ^ deg i) := by
      simp only [mul_zpow, Finset.prod_mul_distrib]
    _ = _ := by rw [hp, hdeg, zpow_zero,one_mul]

theorem evaluation_integral_after_cancellation (pts : Finset Pts) (deg : Pts → ℤ)
    (j : U →* G) (f : Pts → G) (c : G)
    (h : ∀ i ∈ pts, ∃ u : U, f i = c*j u)
    (hdeg : ∑ i ∈ pts, deg i = 0) :
    (∏ i ∈ pts, f i ^ deg i) ∈ j.range := by
  classical
  let u (i : Pts) : U := if hi : i ∈ pts then Classical.choose (h i hi) else 1
  have he (i : Pts) (hi : i ∈ pts) : f i = c*j (u i) := by
    simpa [u,hi] using Classical.choose_spec (h i hi)
  refine ⟨∏ i ∈ pts, u i ^ deg i,?_⟩
  simp only [map_prod,map_zpow]
  exact (evaluation_vertical_cancel pts deg f (fun i => j (u i)) c he hdeg).symm

end Evaluate

#print axioms lift_involutive_coboundary

#print axioms nonvanishing_section
#print axioms evaluation_integral_after_cancellation
end Seven.Tower.Pairing
