import Wild.Simultaneous

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

set_option maxHeartbeats 800000

open Filter Journal.Determinant
variable {j : ℕ} {V : Submodule K E}

variable [Infinite K]

theorem relationStab {x : Fin j → V} (hx : Optimal L x)
    {a : Fin j → L} (ha : a ∈ ker (test L x)) (i : Fin j) :
    a i ∈ scalars L (frame L x) := by
  apply stabilizes
  intro v
  apply inFrame.mpr
  have h : ∀ᶠ t : K in cofinite, finrank K (range (test L x + t • V.mkQ.comp (inc i v L))) ≤
      finrank K (range (test L x)) := by
    apply Eventually.of_forall
    intro t
    rw [← testStep]
    have hh := hx (x + t • (Pi.single i v : Fin j → V))
    rw [fdim, fdim] at hh
    omega
  exact direction_maps_ker_to_range _ _ h ha

theorem lastLayer (x : Fin j → V)
    (h1 : (j+1) * finrank K L ≤ finrank K (frame L x))
    (h2 : ∀ y : Fin (j+1) → V, finrank K (frame L y) < (j+2) * finrank K L) :
    finrank K (frame L x) = (j+1) * finrank K L ∧
    ∃ y : Fin (j+1) → V, finrank K (frame L y) < (j+2) * finrank K L ∧
      finrank K (scalars L (frame L y)) ≤ finrank K L := by
  let W := frame L x
  let A := fun v : V => W.mkQ.comp (ray K L (v:E))
  obtain ⟨v,_,hv⟩ := maxNat (fun _ : V => True) (fun v => finrank K (range (A v)))
    (fun v _ => (A v).finrank_range_le) ⟨0,trivial⟩
  let y : Fin (j+1) → V := Fin.cons v x
  let F := scalars L (frame L y)
  have hy : frame L y = W ⊔ range (ray K L (v:E)) := step x v
  have hker : ker (A v) ≤ F.toSubalgebra.toSubmodule := by
    intro c hc
    apply stabilizes
    intro w
    rw [hy]
    have hh : ∀ᶠ t : K in cofinite, finrank K (range (A v + t • A w)) ≤
        finrank K (range (A v)) := by
      apply Eventually.of_forall
      intro t
      have he : A (v + t • w) = A v + t • A w := by
        apply LinearMap.ext
        intro a
        simp [A, ray, smul_add, smul_comm a t]
      rw [← he]
      exact hv _ trivial
    obtain ⟨a,ha⟩ := direction_maps_ker_to_range _ _ hh hc
    exact Submodule.mem_sup.mpr ⟨_, (Submodule.Quotient.eq W).mp (Eq.symm ha),
      _,⟨a,rfl⟩,sub_add_cancel _ _⟩
  have hkd : finrank K (ker (A v)) ≤ finrank K F := Submodule.finrank_mono hker
  have hdim : finrank K (frame L y) = finrank K (frame L x) + finrank K (range (A v)) := by
    rw [hy]; exact rankSup _ _
  have hgap := gap (divides (le_refl F))
    (dvd_mul_of_dvd_right (show finrank K F ∣ finrank K L from
      ⟨_,(finrank_mul_finrank K F L).symm⟩) (j+2)) (h2 y)
  have hr := (A v).finrank_range_add_finrank_ker
  refine ⟨?_,y,h2 y,F.toSubalgebra.toSubmodule.finrank_le⟩
  rw [show j+2 = (j+1)+1 from rfl, Nat.succ_mul] at hgap
  omega

theorem loss {x : Fin j → V} (hx : Optimal L x)
    (hb : ∀ c ∈ scalars L (frame L x), ∃ a : K, algebraMap K L a = c) :
    finrank K V + j * finrank K L ≤ finrank K (frame L x) + j := by
  classical
  let m : (Fin j → K) →ₗ[K] (Fin j → L) := LinearMap.pi fun i =>
    (Algebra.linearMap K L).comp (proj i)
  have hle : ker (test L x) ≤ range m := by
    intro a ha
    choose b hb' using fun i => hb (a i) (relationStab hx ha i)
    exact ⟨b,funext hb'⟩
  have hm := (Submodule.finrank_mono hle).trans m.finrank_range_le
  rw [finrank_pi, Fintype.card_fin] at hm
  have hh := (test L x).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  rw [fdim]
  omega
end Wild
