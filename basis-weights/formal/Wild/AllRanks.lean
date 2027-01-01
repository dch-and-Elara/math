import Wild.Coordinates
noncomputable section
open Module LinearMap
namespace Wild.Inseparable
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 900000

variable (d : Derivation K L L) {t : L}

omit [FiniteDimensional K L] in
theorem active_pair {r : ℕ} (ht : d t = 1) (h2 : (1:L) + 1 ≠ 0)
    (g : (Fin 2 → L) →ₗ[L] (Fin r → L)) (hg : Function.Injective g) :
    ∃ i j : Fin r, i ≠ j ∧ (∃ x, g (point d x) i ≠ 0) ∧ (∃ x, g (point d x) j ≠ 0) := by
  let v := g (point d 1)
  let w := g (point d (t*t))
  have hv : v ≠ 0 := by
    intro h
    have h1 := hg (h.trans (map_zero g).symm)
    exact one_ne_zero (point_inj d (h1.trans (map_zero (point d)).symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have he : v i • w ≠ w i • v := by
    intro h
    have hz := congrFun (hg (show g (v i • point d (t*t)) = g (w i • point d 1) by
      rw [map_smul,map_smul]; exact h)) 1
    change v i * d (d (t*t)) = w i * d (d 1) at hz
    rw [d.leibniz,ht] at hz
    simp [ht] at hz
    exact hz.elim hi h2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  change v i * w j ≠ w i * v j at hj
  refine ⟨i,j,?_,⟨1,hi⟩,?_⟩
  · rintro rfl; exact hj (mul_comm _ _)
  · by_cases h : v j = 0
    · exact ⟨t*t,fun hw => hj (by rw [h,show w j = 0 from hw,mul_zero,mul_zero])⟩
    · exact ⟨1,h⟩

theorem every_basis (hp : (finrank K L).Prime) (ht : d t = 1) (h2 : (1:L) + 1 ≠ 0)
    (h5 : 5 ≤ finrank K L) (n : ℕ)
    (e : (Fin (2+n) → L) ≃ₗ[L] (Fin (2+n) → L)) :
    let U := changeBasis (tower d n) e
    finrank K (determinants U) + 1 = finrank K L ∧
    (∃ i j, i ≠ j ∧ finrank K L ≤ finrank K (coord U i) + 2 ∧
      finrank K L ≤ finrank K (coord U j) + 2) ∧
    determinants (independentBox U) = ⊤ ∧ U ≠ independentBox U := by
  intro U
  have hd : finrank K (determinants U) + 1 = finrank K L := by
    unfold U
    rw [change_size,(tower_data d n).1]
    exact (graph_values d hp ht h2).2.2
  let g := e.toLinearMap.comp (liftPlane L n)
  have hg : Function.Injective g := e.injective.comp (lift_inj n)
  obtain ⟨i,j,hij,hi,hj⟩ := active_pair d ht h2 g hg
  have big (k : Fin (2+n)) (hk : ∃ x, g (point d x) k ≠ 0) :
      finrank K L ≤ finrank K (coord U k) + 2 := by
    let f : (Fin 2 → L) →ₗ[L] L := (LinearMap.proj k).comp g
    obtain ⟨x,hx⟩ := hk
    apply (projection_bound d hp ht f x hx).trans
    apply Nat.add_le_add_right
    apply Submodule.finrank_mono
    rintro _ ⟨y,rfl⟩
    exact ⟨_,⟨_,lift_mem d n y,rfl⟩,rfl⟩
  have bi := big i hi
  have bj := big j hj
  have htop := two_large hp (by omega) U (by omega) i j hij (by omega)
  refine ⟨hd,⟨i,j,hij,bi,bj⟩,htop,fun h => ?_⟩
  have hx := congrArg determinants h
  rw [htop] at hx
  rw [hx,finrank_top] at hd
  omega

/-- Purely inseparable equality examples, of every rank at least two.
    Independent coordinate choices lose a dimension constraint in every basis. -/
theorem all_ranks (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    let V := tower (dt p) n
    IsPurelyInseparable (Base p) (RF p) ∧ finrank (Base p) (RF p) = p ∧
    dt p RatFunc.X = 1 ∧
    finrank (Base p) V = p + n ∧
    determinants V = range (dt p).toLinearMap ∧ scalars (RF p) (determinants V) = ⊥ ∧
    finrank (Base p) (determinants V) + 1 = p ∧
    finrank (Base p) V = finrank (Base p) (determinants V) +
      (2+n-1) * finrank (Base p) (scalars (RF p) (determinants V)) ∧
    ∀ e : (Fin (2+n) → RF p) ≃ₗ[RF p] (Fin (2+n) → RF p),
      let U := changeBasis V e
      finrank (Base p) (determinants U) + 1 = p ∧
      (∃ i j, i ≠ j ∧ p ≤ finrank (Base p) (coord U i) + 2 ∧
        p ≤ finrank (Base p) (coord U j) + 2) ∧
      determinants (independentBox U) = ⊤ ∧ U ≠ independentBox U := by
  intro V
  have h2 : (1 : RF p) + 1 ≠ 0 := by
    rw [one_add_one_eq_two,← Nat.cast_two,Ne,CharP.cast_eq_zero_iff (RF p) p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have prime : (finrank (Base p) (RF p)).Prime := by rw [degree]; exact Fact.out
  have small := graph_values (dt p) prime (dt_X p) h2
  have hdim : finrank (Base p) V = p + n := (tower_data (dt p) n).2.trans (by rw [degree])
  have he : determinants V = determinants (plane (dt p)) := (tower_data (dt p) n).1
  have hs := he.symm ▸ small.2.1
  have hcod : finrank (Base p) (determinants V) + 1 = p := by
    rw [he,small.2.2,degree]
  refine ⟨purely p,degree p,dt_X p,hdim,he.trans small.1,hs,hcod,?_,?_⟩
  · rw [hdim,hs,IntermediateField.finrank_bot,mul_one]; omega
  · intro e
    have a := every_basis (dt p) prime (dt_X p) h2 (by rw [degree]; exact hp) n e
    rw [degree] at a
    exact a
end Wild.Inseparable
