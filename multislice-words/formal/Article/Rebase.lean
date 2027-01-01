import Article.Listing

namespace Multislice
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

namespace Binary
abbrev F := ZMod 2
variable {I B G V : Type} [AddCommGroup G] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {R K : Finset I}

def flag (K z : Finset I) : K → F := fun i => if i.val ∈ z then 1 else 0

@[simp] theorem flag_zero : flag K ∅ = 0 := by ext; simp [flag]

theorem flag_onto (y : K → F) : ∃ z ⊆ K, flag K z = y := by
  let z := K.attach.filter fun i => y i = 1
  refine ⟨z.image Subtype.val,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property
  funext i
  have e : i.val ∈ z.image Subtype.val ↔ y i = 1 := by
    constructor
    · intro h
      obtain ⟨j,hj,u⟩ := mem_image.mp h
      have b : j = i := Subtype.ext u
      exact b ▸ (mem_filter.mp hj).2
    exact fun q => mem_image_of_mem _ (show i ∈ z from mem_filter.mpr ⟨mem_attach _ _,q⟩)
  have b : ∀ a : F, a=0 ∨ a=1 := by decide
  rw [flag]
  rcases b (y i) with h|h <;> simp [e,h]

def maskOf (L : Dual F (K → F)) : Finset I :=
  (K.attach.filter (fun i => L (Pi.single i 1) = 1)).image Subtype.val

theorem mask_mem (L : Dual F (K → F)) {i : I} :
    i ∈ maskOf L ↔ ∃ a : K, a.val=i ∧ L (Pi.single a 1)=1 := by
  simp only [maskOf,mem_image,mem_filter,mem_attach,true_and]
  exact exists_congr fun _ => and_comm

theorem mask_subset (L : Dual F (K → F)) : maskOf L ⊆ K := by
  intro i h
  obtain ⟨a,rfl,_⟩ := mask_mem L |>.mp h
  exact a.property

theorem mask_value (L : Dual F (K → F)) {z} (hz : z⊆K) :
    (L (flag K z)).val = bit (maskOf L) z := by
  induction z using Finset.induction_on with
  | empty => simp [bit]
  | @insert i z hi ih =>
    let a : K := ⟨i,hz (mem_insert_self _ _)⟩
    have b : flag K (insert i z) = flag K z + Pi.single a 1 := by
      funext j
      by_cases e : j=a
      · subst j; simp [flag,a,hi]
      have u : j.val≠i := fun h => e (Subtype.ext h)
      simp [flag,u,Pi.single_eq_of_ne e]
    have m : i∈maskOf L ↔ L (Pi.single a 1)=1 := by
      rw [mask_mem]
      exact ⟨fun ⟨j,e,t⟩ => (show j=a from Subtype.ext e) ▸ t,fun h => ⟨a,rfl,h⟩⟩
    rw [b,map_add,ZMod.val_add,ih (Subset.trans (subset_insert _ _) hz),bit_insert hi]
    have t : ∀ u : F, u = 0 ∨ u = 1 := by decide
    rcases t (L (Pi.single a 1)) with h|h <;> simp [m,h,bit,ZMod.val_one_eq_one_mod]; omega

theorem spanning_coordinates (L : I → Dual F V)
    (span : Submodule.span F (L '' (R : Set I)) = ⊤) :
    ∃ K : Finset I, K ⊆ R ∧ K.card = finrank F V ∧
      ∃ e : V ≃ₗ[F] (K → F), ∀ v (i : K), e v i = L i v := by
  obtain ⟨J,a,inj,sp,li⟩ := exists_linearIndependent' F (fun i : R => L i)
  let _ : Fintype J := Fintype.ofInjective a inj
  let f : J → I := fun j => a j
  let K := univ.image f
  have c : K⊆R := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (a j).property
  let g : J → K := fun j => ⟨f j,mem_image_of_mem f (mem_univ j)⟩
  have bij : Function.Bijective g := by
    refine ⟨fun i j h => inj (Subtype.ext (congrArg (fun k : K => k.val) h)),?_⟩
    intro i
    obtain ⟨j,_,e⟩ := mem_image.mp i.property
    exact ⟨j,Subtype.ext e⟩
  have top : ⊤ ≤ Submodule.span F (Set.range ((fun i : R => L i) ∘ a)) := by
    rw [sp,←span]
    exact Submodule.span_mono fun _ ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩
  let b := Basis.mk li top
  let B := b.reindex (Equiv.ofBijective g bij)
  let e := (Module.evalEquiv F V).trans B.dualBasis.equivFun
  refine ⟨K,c,?_,e,?_⟩
  · rw [e.finrank_eq,Module.finrank_pi,Fintype.card_coe]
  intro v i
  obtain ⟨j,rfl⟩ := bij.2 i
  have bv : B (g j) = L (a j) := by
    change b.reindex (Equiv.ofBijective g bij) ((Equiv.ofBijective g bij) j) = _
    rw [Basis.reindex_apply,Equiv.symm_apply_apply]
    exact Basis.mk_apply li top j
  rw [show e v (g j) = (Module.evalEquiv F V v) (B (g j)) from B.dualBasis_equivFun _ _,bv]
  rfl

theorem pattern_of_spanning {f : Word I B → G} (L : I → Dual F V) (w : V → Word I B)
    {S : Finset (Word I B)} (hs : ∀ y, y∈S ↔ ∃ u, w u=y)
    (span : Submodule.span F (L '' (R : Set I)) = ⊤)
    (out : ∀ i, i∉R → L i=0)
    (reads : ∀ i z u, w z i=w u i ↔ L i z=L i u)
    (fixed : ∀ z, content R (w z) = content R (w 0))
    (nz : f (w 0) ≠ 0) (torsion : f (w 0)+f (w 0)=0) (constant : ∀ z, f (w z) = f (w 0)) :
    Nonempty (Pattern R S f (finrank F V)) := by
  obtain ⟨K,hk,d,e,coord⟩ := spanning_coordinates L span
  let M : I → Dual F (K → F) := fun i => (L i).comp e.symm.toLinearMap
  let W := fun z => w (e.symm (flag K z))
  have z : W ∅ = w 0 := by simp [W]
  refine ⟨⟨K,hk,d,W,fun i => maskOf (M i),⟨fun i => mask_subset _,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  · intro i hi
    ext j; simp [mask_mem,M,out i hi]
  · intro i u hu v hv
    rw [←mask_value (M i) hu,←mask_value (M i) hv,(ZMod.val_injective 2).eq_iff]
    exact reads _ _ _
  · rw [z];exact fun h => (h torsion).elim
  · rw [z];exact fun _ _ => fixed _
  · intro i hi
    refine ⟨i,hk hi,?_⟩
    have q (a : K) : M i (Pi.single a 1) = (Pi.single a 1 : K → F) (⟨i,hi⟩:K) := by
      change L i (e.symm _) = _
      rw [←coord _ ⟨i,hi⟩,e.apply_symm_apply]
    ext j
    rw [mask_mem,mem_singleton]
    constructor
    · rintro ⟨a,rfl,p⟩
      rw [q] at p
      by_contra v
      rw [Pi.single_eq_of_ne (show (⟨i,hi⟩:K) ≠ a from fun u => v (congrArg Subtype.val u.symm))] at p
      exact zero_ne_one p
    intro v
    subst j
    exact ⟨⟨i,hi⟩,rfl,by rw [q,Pi.single_eq_same]⟩
  · ext y
    rw [hs,mem_image]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨z,hz,r⟩ := flag_onto (e u)
      exact ⟨z,mem_powerset.mpr hz,by simp [W,r]⟩
    rintro ⟨a,_,rfl⟩
    exact ⟨_,rfl⟩
  · intro u _
    rw [z,show f (W u)=f (w 0) from constant _]
    have eq : -f (w 0)=f (w 0) := (neg_eq_iff_add_eq_zero.mpr torsion)
    generalize u.card = n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,←ih,neg_one_smul,eq]
  rw [z]; exact nz
def readMask (K L : Finset I) : Dual F (K → F) :=
  ∑ j ∈ K.attach.filter (fun j => j.val ∈ L), (Pi.basisFun F K).dualBasis j

theorem mask_roundtrip {L : Finset I} (h : L ⊆ K) : maskOf (readMask K L) = L := by
  have q (a : K) : readMask K L (Pi.single a 1) = if a.val ∈ L then 1 else 0 := by
    unfold readMask
    rw [LinearMap.sum_apply]
    simp only [Basis.dualBasis_apply,Pi.basisFun_repr,Pi.single_apply]
    simp
  ext i
  rw [mask_mem]
  constructor
  · rintro ⟨a,rfl,t⟩
    by_contra e
    rw [q,ite_eq_right e] at t
    exact zero_ne_one t
  intro e
  exact ⟨⟨i,h e⟩,rfl,by rw [q,ite_eq_left e]⟩

theorem pattern_dual {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}
    (p : Pattern R S f d) :
    Submodule.span F ((fun i => readMask p.K (p.L i)) '' (R : Set I)) = ⊤ ∧
    ∀ i z, z ⊆ p.K → (readMask p.K (p.L i) (flag p.K z)).val = bit (p.L i) z := by
  constructor
  · let b := (Pi.basisFun F p.K).dualBasis
    apply top_unique
    rw [←b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    obtain ⟨i,m,u⟩ := p.basis a.val a.property
    refine ⟨i,m,?_⟩
    change readMask p.K (p.L i) = (Pi.basisFun F p.K).dualBasis a
    rw [u,readMask]
    have g : (p.K.attach.filter (fun j => j.val ∈ ({a.val} : Finset I))) = {a} := by
      ext j
      rw [mem_filter,mem_singleton,mem_singleton]
      exact ⟨fun h => Subtype.ext h.2,fun h => ⟨mem_attach _ _,congrArg Subtype.val h⟩⟩
    rw [g,sum_singleton]
  intro i z hz
  rw [mask_value _ hz,mask_roundtrip (p.law.sub i)]
#print axioms pattern_dual
#print axioms pattern_of_spanning
end Binary
end
end Multislice
