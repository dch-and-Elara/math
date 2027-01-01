import Article.Codes

/-! Saturate the integral lattice before extending coefficients. The projection
to one content commutes with saturation; the quotient has no integer torsion. -/
namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

section
variable {E : Type} [AddCommGroup E]

def saturatedSpan (L : AddSubgroup E) : Submodule ℤ E where
  carrier := {x | ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ L}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm m n x]
    exact L.add_mem (L.zsmul_mem hx n) (L.zsmul_mem hy m)
  smul_mem' := by
    rintro a x ⟨n,hn,hx⟩
    exact ⟨n,hn,by rw [smul_comm];exact L.zsmul_mem hx a⟩

theorem saturated_free (L : AddSubgroup E) :
    Module.IsTorsionFree ℤ (E ⧸ saturatedSpan L) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro n y hy
  obtain ⟨x,rfl⟩ := (saturatedSpan L).mkQ_surjective y
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨m,hm,t⟩ := hy
  by_cases h : n=0
  · exact Or.inl h
  exact Or.inr ⟨m*n,mul_ne_zero hm h,by rw [mul_smul];exact t⟩

theorem saturated_summand [Module.Finite ℤ E] (L : AddSubgroup E) :
    ∃ Q : Submodule ℤ E, IsCompl (saturatedSpan L) Q := by
  let D := saturatedSpan L
  let : Module.IsTorsionFree ℤ (E ⧸ D) := saturated_free L
  let : Module.Free ℤ (E ⧸ D) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s,hs⟩ := D.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.mkQ_surjective)
  let p : E →ₗ[ℤ] E := LinearMap.id - s.comp D.mkQ
  have into (x) : p x ∈ D := by
    have e : D.mkQ (s (D.mkQ x)) = D.mkQ x := DFunLike.congr_fun hs (D.mkQ x)
    rw [← D.ker_mkQ,LinearMap.mem_ker]
    change D.mkQ (p x)=0
    simp only [p,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,e,sub_self]
  let r : E →ₗ[ℤ] D := p.codRestrict D into
  refine ⟨LinearMap.ker r,LinearMap.isCompl_of_proj (f:=r) ?_⟩
  intro x
  apply Subtype.ext
  change (x:E) - s (D.mkQ x) = x
  have h : D.mkQ x = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact x.property
  rw [h,map_zero,sub_zero]

end

variable {I B P G : Type} [Fintype I] [Fintype B] [AddCommGroup G]
  (μ : P → ℕ) (ν : B → ℕ)

theorem pure_direct_summand :
    ∃ Q : Submodule ℤ (Word I B → ℤ), IsCompl (saturatedSpan (ACode I ℤ μ ν)) Q :=
  saturated_summand _

def componentMap (I : Type) [Fintype I] (ν : B → ℕ) (G : Type) [AddCommGroup G] :
    (Word I B → G) →+ (Word I B → G) where
  toFun f x := if content univ x=ν then f x else 0
  map_zero' := by ext; simp
  map_add' f g := by ext x; by_cases e : content univ x=ν <;> simp [e]

def whole (I B : Type) [Fintype I] (μ : P → ℕ) (G : Type) [AddCommGroup G] : AddSubgroup (Word I B → G) :=
  AddSubgroup.closure {f | ∃ (b : I → P) (x : Word I B) (c : G), Shape b μ ∧ f = alt b x c}

omit [Fintype B] in
theorem piece_le : ACode I G μ ν ≤ whole I B μ G := by
  apply (AddSubgroup.closure_le ..).mpr
  rintro _ ⟨b,x,c,h,_,rfl⟩
  exact AddSubgroup.subset_closure ⟨b,x,c,h,rfl⟩

theorem project_whole :
    whole I B μ G ≤ (ACode I G μ ν).comap (componentMap I ν G) := by
  apply (AddSubgroup.closure_le ..).mpr
  rintro _ ⟨b,x,c,h,rfl⟩
  change componentMap I ν G (alt b x c) ∈ ACode I G μ ν
  have e : componentMap I ν G (alt b x c) =
      if content univ x=ν then alt b x c else 0 := by
    ext y
    change (if content univ y=ν then alt b x c y else 0) = _
    by_cases u : alt b x c y=0
    · split_ifs <;> simp [u]
    rw [alt_content u]
    split <;> rfl
  rw [e]
  split
  next eq => exact alt_mem h eq c
  exact AddSubgroup.zero_mem _

theorem content_saturation :
    (saturatedSpan (whole I B μ ℤ)).toAddSubgroup.map (componentMap I ν ℤ) =
    (saturatedSpan (ACode I ℤ μ ν)).toAddSubgroup := by
  apply le_antisymm
  · rintro _ ⟨x,⟨n,hn,hx⟩,rfl⟩
    exact ⟨n,hn,by rw [←map_zsmul]; exact project_whole μ ν hx⟩
  rintro x ⟨n,hn,hx⟩
  refine ⟨x,⟨n,hn,piece_le μ ν hx⟩,?_⟩
  have eq : componentMap I ν ℤ (n • x) = n • x := by
    have t : ACode I ℤ μ ν ≤ (componentMap I ν ℤ).eqLocus (AddMonoidHom.id _) := by
      apply (AddSubgroup.closure_le ..).mpr
      rintro _ ⟨b,z,c,h,hz,rfl⟩
      change componentMap I ν ℤ (alt b z c) = alt b z c
      ext y
      change (if content univ y=ν then alt b z c y else 0) = alt b z c y
      by_cases u : alt b z c y=0
      · simp [u]
      rw [ite_eq_left ((alt_content u).trans hz)]
    exact t hx
  rw [map_zsmul] at eq
  ext y
  exact mul_left_cancel₀ hn (show n * componentMap I ν ℤ x y = n * x y from congrFun eq y)

omit [Fintype B] in
theorem extension_eq :
    BCode I G μ ν =
    AddSubgroup.closure {f | ∃ (z : Word I B → ℤ) (g : G),
      z ∈ saturatedSpan (ACode I ℤ μ ν) ∧ f = fun x => z x • g} := by
  unfold BCode
  congr 1
  ext f
  constructor
  · rintro ⟨z,n,g,h,m,e⟩
    exact ⟨z,g,⟨n,h,m⟩,e⟩
  rintro ⟨z,g,⟨n,h,m⟩,e⟩
  exact ⟨z,n,g,h,m,e⟩

theorem conjugate_price [Fintype P] :
    price μ = ∏ j ∈ range (size μ), (j+1) ^ (univ.filter (fun a => j < μ a)).card := by
  have row (a : P) : (μ a).factorial = ∏ j ∈ range (size μ), if j < μ a then j+1 else 1 := by
    rw [Nat.factorial_eq_prod_range_add_one, ← prod_filter]
    have b : μ a ≤ size μ := single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) (mem_univ a)
    have e : (range (size μ)).filter (fun j => j < μ a) = range (μ a) := by
      ext j; simp only [mem_filter,mem_range]; omega
    rw [e]
  unfold price
  simp_rw [row]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => by rw [← prod_filter,prod_const]

#print axioms conjugate_price
#print axioms pure_direct_summand
#print axioms content_saturation
#print axioms extension_eq

end
end Multislice


