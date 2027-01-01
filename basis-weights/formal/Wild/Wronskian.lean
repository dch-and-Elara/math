import Wild.RationalDiff
import Wild.Prescribed
noncomputable section
open Module LinearMap
namespace Wild.Inseparable
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 900000

variable (d : Derivation K L L) {t : L}

def constants : IntermediateField K L := {
  carrier := {x | d x = 0}
  zero_mem' := map_zero d
  one_mem' := d.map_one_eq_zero
  add_mem' := fun ha hb => (map_add d _ _).trans (by rw [ha,hb,add_zero])
  mul_mem' := fun ha hb => (d.leibniz _ _).trans (by rw [ha,hb,smul_zero,smul_zero,add_zero])
  inv_mem' := fun {x} ha => by change d x = 0 at ha; change d x⁻¹ = 0; rw [d.leibniz_inv,ha,smul_zero]
  algebraMap_mem' := d.map_algebraMap }

omit [FiniteDimensional K L] in
theorem constant_iff (hp : (finrank K L).Prime) (ht : d t = 1) (x : L) :
    d x = 0 ↔ ∃ a : K, algebraMap K L a = x := by
  let := IntermediateField.isSimpleOrder_of_finrank_prime K L hp
  change x ∈ constants d ↔ _
  rcases eq_bot_or_eq_top (constants d) with h|h
  · rw [h]; exact IntermediateField.mem_bot
  · have h0 : t ∈ constants d := by rw [h]; trivial
    exact (one_ne_zero (ht.symm.trans h0)).elim

def wr (y : L) : L →ₗ[K] L := d y • LinearMap.id - y • d.toLinearMap

omit [FiniteDimensional K L] in
theorem differentiate (x y : L) :
    d (wr d y x) = x * d (d y) - y * d (d x) := by
  change d (d y * x - y * d x) = _
  rw [map_sub, d.leibniz, d.leibniz]
  simp only [smul_eq_mul]
  ring

theorem line_bound (hp : (finrank K L).Prime) (ht : d t = 1)
    (U : Submodule K L) (h : ∀ x ∈ U, ∀ y ∈ U, x * d (d y) = y * d (d x)) :
    finrank K U ≤ 2 := by
  by_cases hu : U = ⊥
  · rw [hu,finrank_bot]; decide
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  have h1 : U.map (wr d y) ≤ Submodule.span K {(1:L)} := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := (constant_iff d hp ht _).mp
      ((differentiate d x y).trans (sub_eq_zero.mpr (h x hx y hy)))
    exact Submodule.mem_span_singleton.mpr ⟨a,by rwa [Algebra.smul_def,mul_one]⟩
  have h2 : U ⊓ ker (wr d y) ≤ Submodule.span K {y} := by
    intro x hx
    have hw : d y * x - y * d x = 0 := hx.2
    have hz : d (x/y) = 0 := by
      rw [d.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_comm x,
        sub_eq_zero.mpr (sub_eq_zero.mp hw).symm,mul_zero]
    obtain ⟨a,ha⟩ := (constant_iff d hp ht _).mp hz
    exact Submodule.mem_span_singleton.mpr ⟨a,by rw [Algebra.smul_def,ha,div_mul_cancel₀ _ hn]⟩
  have m := Submodule.finrank_mono h1
  have n := Submodule.finrank_mono h2
  rw [finrank_span_singleton one_ne_zero] at m
  rw [finrank_span_singleton hn] at n
  rw [← dimMap U (wr d y)]
  exact Nat.add_le_add m n

def point : L →ₗ[K] (Fin 2 → L) := LinearMap.pi ![LinearMap.id,d.toLinearMap.comp d.toLinearMap]
def plane := range (point d)

omit [FiniteDimensional K L] in
theorem point_inj : Function.Injective (point d) := fun _ _ h => congrFun h 0

omit [FiniteDimensional K L] in
theorem value (x y : L) :
    Wild.det ![point d x, point d y] = x * d (d y) - y * d (d x) := by
  simp [Wild.det,Matrix.det_fin_two,point,mul_comm]

theorem projection_bound (hp : (finrank K L).Prime) (ht : d t = 1)
    (f : (Fin 2 → L) →ₗ[L] L) (w : L) (hw : f (point d w) ≠ 0) :
    finrank K L ≤ finrank K (range ((f.restrictScalars K).comp (point d))) + 2 := by
  let g := (f.restrictScalars K).comp (point d)
  have b : finrank K (ker g) ≤ 2 := by
    apply line_bound d hp ht
    intro x hx y hy
    have hxy : (x * d (d y) - y * d (d x)) • point d w =
        (w * d (d y) - y * d (d w)) • point d x +
        (x * d (d w) - w * d (d x)) • point d y := by
      ext i; fin_cases i <;> simp [point] <;> ring
    have he := congrArg f hxy
    rw [map_smul,map_add,map_smul,map_smul,show f (point d x) = 0 from hx,
      show f (point d y) = 0 from hy,smul_zero,smul_zero,add_zero,smul_eq_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hw)
  exact g.finrank_range_add_finrank_ker ▸ Nat.add_le_add_left b _

theorem graph_values (hp : (finrank K L).Prime) (ht : d t = 1)
    (h2 : (1:L) + 1 ≠ 0) :
    determinants (plane d) = range d.toLinearMap ∧
    scalars L (determinants (plane d)) = ⊥ ∧
    finrank K (determinants (plane d)) + 1 = finrank K L := by
  let D := determinants (plane d)
  have hi : D ≤ range d.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := (z 0).property
    obtain ⟨y,hy⟩ := (z 1).property
    dsimp only
    rw [show (fun i => (z i).val) = ![point d x,point d y] by
      funext i; fin_cases i; exact hx.symm; exact hy.symm, value]
    exact ⟨wr d y x,differentiate d x y⟩
  have hmem : (1:L) + 1 ∈ D := by
    let z : Fin 2 → plane d := ![⟨point d 1,1,rfl⟩,⟨point d (t*t),t*t,rfl⟩]
    apply Submodule.subset_span
    refine ⟨z,?_⟩
    change Wild.det ![point d 1,point d (t*t)] = _
    rw [value,d.leibniz,ht]
    simp [ht]
  have hker : Submodule.span K {(1:L)} ≤ ker d.toLinearMap :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr d.map_one_eq_zero)
  have hk := Submodule.finrank_mono hker
  rw [finrank_span_singleton one_ne_zero] at hk
  have hv := d.toLinearMap.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_mono hi
  have hs : scalars L D = ⊥ := by
    let := IntermediateField.isSimpleOrder_of_finrank_prime K L hp
    rcases eq_bot_or_eq_top (scalars L D) with h|h
    · exact h
    have he : D = ⊤ := by
      refine top_unique (fun x _ => ?_)
      have hx : x / (1+1) ∈ scalars L D := by rw [h]; trivial
      simpa only [smul_eq_mul,div_mul_cancel₀ _ h2] using acts hx hmem
    rw [he,finrank_top] at hd
    omega
  have hb := (Prescribed.maximum_dimension D (r := 2) (by decide)).2
    (show finrank K (plane d) ∈ _ from ⟨plane d,rfl,rfl⟩)
  rw [hs,IntermediateField.finrank_bot,show finrank K (plane d) = finrank K L from
    finrank_range_of_inj (point_inj d)] at hb
  exact ⟨Submodule.eq_of_le_of_finrank_le hi (by change _ ≤ finrank K D; omega),hs,show finrank K D + 1 = _ by omega⟩

end Wild.Inseparable
