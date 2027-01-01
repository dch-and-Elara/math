import Wild.Frame

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

set_option maxHeartbeats 800000

open Filter Journal.Determinant
variable {j : ℕ} {V : Submodule K E}

def inc (i : Fin j) (v : V) (L : Type*) [Field L] [Algebra K L] [Module L E]
    [IsScalarTower K L E] : (Fin j → L) →ₗ[K] E :=
  (ray K L (v:E)).comp (proj i)

def aug (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) (d : K) (u : (Fin j → L) →ₗ[K] E) :
    (L × (V →ₗ[K] (Fin j → L))) →ₗ[K] (V →ₗ[K] (E ⧸ V)) where
  toFun p := V.mkQ.comp
    (d • (p.1 • V.subtype) - (comb L x + u).comp p.2)
  map_add' := by
    intro a b
    apply LinearMap.ext; intro v
    simp only [comp_apply, Prod.fst_add, Prod.snd_add, LinearMap.sub_apply, LinearMap.smul_apply, add_smul, smul_add,
      LinearMap.add_apply, map_add, map_sub]
    abel
  map_smul' := by
    intro a b
    apply LinearMap.ext; intro v
    simp only [comp_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.sub_apply, LinearMap.smul_apply, map_smul,
      RingHom.id_apply, smul_assoc a b.1, smul_comm d a, ← smul_sub]

def bigTest (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) := aug L x 1 0

def dir (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (i : Fin j) (v : V) := aug L (0 : Fin j → V) 0 (inc i v L)

theorem bigEval (x : Fin j → V) (p : L × (V →ₗ[K] (Fin j → L))) (v : V) :
    bigTest L x p v = V.mkQ (p.1 • (v:E) - comb L x (p.2 v)) := by
  simp [bigTest, aug]

theorem dirEval (i : Fin j) (v : V) (p : L × (V →ₗ[K] (Fin j → L))) (w : V) :
    dir L i v p w = V.mkQ (-(p.2 w i • (v:E))) := by
  simp [dir, aug, inc, comb, ray]

theorem bigStep (x : Fin j → V) (i : Fin j) (v : V) (t : K) :
    bigTest L (x + t • (Pi.single i v : Fin j → V)) =
      bigTest L x + t • dir L i v := by
  apply LinearMap.ext; intro p
  apply LinearMap.ext; intro w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, bigEval, dirEval, shift, map_sub, map_add, map_smul, map_neg,
    smul_neg]
  abel

theorem testStep (x : Fin j → V) (i : Fin j) (v : V) (t : K) :
    test L (x + t • (Pi.single i v : Fin j → V)) =
      test L x + t • V.mkQ.comp (inc i v L) := by
  apply LinearMap.ext; intro a
  simp only [test, comp_apply, shift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rfl

theorem liftCoeffs (x : Fin j → V) {c : L} (hc : c ∈ scalars L (frame L x)) :
    ∃ f : V →ₗ[K] (Fin j → L), bigTest L x (c,f) = 0 := by
  let g : V →ₗ[K] (E ⧸ V) := V.mkQ.comp (c • V.subtype)
  have hg (v : V) : g v ∈ range (test L x) :=
    inFrame.mp (acts hc (show (v:E) ∈ frame L x from Submodule.mem_sup_left v.property))
  obtain ⟨s,hs⟩ := (test L x).rangeRestrict.exists_rightInverse_of_surjective
    (test L x).range_rangeRestrict
  refine ⟨s.comp (g.codRestrict _ hg), ?_⟩
  apply LinearMap.ext; intro v
  rw [bigEval, map_sub, LinearMap.zero_apply, sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (g.codRestrict _ hg v)).symm
end Wild
