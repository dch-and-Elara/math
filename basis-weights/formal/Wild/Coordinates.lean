import Wild.Padding
noncomputable section
open Module LinearMap
namespace Wild.Inseparable
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 900000

variable {r : ℕ}

def coord (U : Submodule K (Fin r → L)) (i : Fin r) : Submodule K L :=
  U.map (LinearMap.proj i)

def independentBox (U : Submodule K (Fin r → L)) :=
  Submodule.pi Set.univ (coord U)

def changeBasis (U : Submodule K (Fin r → L))
    (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) :=
  U.map (e.toLinearMap.restrictScalars K)

theorem box_size (U : Submodule K (Fin r → L)) :
    finrank K (independentBox U) = ∑ i, finrank K (coord U i) := by
  let a : ((i : Fin r) → coord U i) →ₗ[K] (Fin r → L) :=
    LinearMap.pi fun i => (coord U i).subtype.comp (LinearMap.proj i)
  have hi : Function.Injective a := by
    intro x y h; funext i; exact Subtype.ext (congrFun h i)
  have hr : range a = independentBox U := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Submodule.mem_pi.mpr (fun i _ => (y i).property)
    · intro hx
      exact ⟨fun i => ⟨x i, Submodule.mem_pi.mp hx i trivial⟩,rfl⟩
  rw [← hr,finrank_range_of_inj hi,Module.finrank_pi_fintype]

theorem det_change (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (z : Fin r → Fin r → L) :
    Wild.det (fun i => e (z i)) = (LinearEquiv.det e : L) * Wild.det z := by
  have he : (Matrix.of (fun i => e (z i))).transpose =
      LinearMap.toMatrix' e.toLinearMap * (Matrix.of z).transpose := by
    ext i j
    exact (congrFun (LinearMap.toMatrix'_mulVec e.toLinearMap (z j)) i).symm
  unfold Wild.det
  rw [← Matrix.det_transpose,he,Matrix.det_mul,Matrix.det_transpose,
      LinearMap.det_toMatrix',LinearEquiv.coe_det]

omit [FiniteDimensional K L] in
theorem det_space_change (U : Submodule K (Fin r → L))
    (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    determinants (changeBasis U e) =
      (determinants U).map ((LinearEquiv.det e : L) • (LinearMap.id : L →ₗ[K] L)) := by
  unfold determinants
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    choose v hv he using fun i => (show ∃ y ∈ U, e y = (z i).val from (z i).property)
    refine ⟨Wild.det v,⟨fun i => ⟨v i,hv i⟩,rfl⟩,?_⟩
    change (LinearEquiv.det e : L) * Wild.det v = Wild.det _
    rw [← det_change, funext he]
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨fun i => ⟨_,(z i).val,(z i).property,rfl⟩,det_change e (fun i => (z i).val)⟩

theorem change_size (U : Submodule K (Fin r → L))
    (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    finrank K (determinants (changeBasis U e)) = finrank K (determinants U) := by
  rw [det_space_change]
  let m := (LinearEquiv.det e : L) • (LinearMap.id : L →ₗ[K] L)
  have hi : Function.Injective m := fun _ _ h => mul_left_cancel₀ (LinearEquiv.det e).ne_zero h
  have h := dimMap (determinants U) m
  rwa [ker_eq_bot.mpr hi,inf_bot_eq,finrank_bot,add_zero] at h

theorem coord_positive (U : Submodule K (Fin r → L)) (hu : 0 < finrank K (determinants U))
    (i : Fin r) : 0 < finrank K (coord U i) := by
  by_contra! h
  have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have he : determinants U = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨z,rfl⟩
    have hi (j : Fin r) : (z j).val i = 0 := by
      have hm : (z j).val i ∈ coord U i := ⟨_,(z j).property,rfl⟩
      rwa [hz,Submodule.mem_bot] at hm
    change (Matrix.of fun j => (z j).val).det = 0
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [Finset.prod_eq_zero (f := fun k => (Matrix.of fun j => (z j).val) (σ k) k) (Finset.mem_univ i) (show
      (Matrix.of fun j => (z j).val) (σ i) i = 0 from hi _),smul_zero]
  rw [he,finrank_bot] at hu
  omega

theorem overflow (hp : (finrank K L).Prime) (hr : 0 < r)
    (U : Submodule K (Fin r → L)) (hu : 0 < finrank K (determinants U))
    (h : finrank K L + (r - 1) ≤ finrank K (independentBox U)) :
    determinants (independentBox U) = ⊤ := by
  let W := independentBox U
  let D := determinants W
  have hw : U ≤ W := fun x hx => Submodule.mem_pi.mpr (fun _ _ => ⟨x,hx,rfl⟩)
  have hD : determinants U ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact Submodule.subset_span ⟨fun i => ⟨_,hw (z i).property⟩,rfl⟩
  have hn : D ≠ ⊥ := fun hz => by
    have hh := Submodule.finrank_mono hD
    rw [hz,finrank_bot] at hh
    omega
  let := IntermediateField.isSimpleOrder_of_finrank_prime K L hp
  rcases eq_bot_or_eq_top (scalars L D) with hf|hf
  · have hm := (Prescribed.maximum_dimension D hr).2
      (show finrank K W ∈ _ from ⟨W,rfl,rfl⟩)
    rw [hf,IntermediateField.finrank_bot,mul_one] at hm
    exact D.eq_top_of_finrank_eq (le_antisymm D.finrank_le
      (Nat.le_of_add_le_add_right (h.trans hm)))
  · obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    refine top_unique (fun x _ => ?_)
    have hx : x/a ∈ scalars L D := by rw [hf]; trivial
    simpa only [smul_eq_mul,div_mul_cancel₀ _ hne] using acts hx ha

theorem two_large (hp : (finrank K L).Prime) (hr : 0 < r)
    (U : Submodule K (Fin r → L)) (hu : 0 < finrank K (determinants U))
    (i j : Fin r) (hne : i ≠ j)
    (hm : finrank K L < finrank K (coord U i) + finrank K (coord U j)) :
    determinants (independentBox U) = ⊤ := by
  apply overflow hp hr U hu
  rw [box_size]
  let f := fun k => finrank K (coord U k) - 1
  have hsum : ∑ k, finrank K (coord U k) = ∑ k, f k + r := by
    calc
      _ = ∑ k, (f k + 1) := Finset.sum_congr rfl (fun k _ =>
        (Nat.sub_add_cancel (coord_positive U hu k)).symm)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hle := Finset.sum_le_sum_of_subset (f := f)
    (Finset.subset_univ ({i,j} : Finset (Fin r)))
  rw [Finset.sum_pair hne] at hle
  rw [hsum]
  unfold f at *
  omega

end Wild.Inseparable
