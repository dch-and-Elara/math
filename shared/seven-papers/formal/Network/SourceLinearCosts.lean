import Network.SourceIndex
import Patches.Dimension

namespace Network.Source
open Set Filter
open scoped _root_.Topology

private theorem linear_recover {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (f : X →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Z)
    (h : ∀ x y, f x = f y → g x = g y) :
    ∃ d : Y →ₗ[ℝ] Z, ∀ x, d (f x) = g x := by
  obtain ⟨l,hl⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨d,hd⟩ := (g.comp l).exists_extend
  refine ⟨d,fun x => ?_⟩
  have hx : d (f x) = g (l (f.rangeRestrict x)) := DFunLike.congr_fun hd (f.rangeRestrict x)
  exact hx.trans (h _ _ (congrArg Subtype.val (DFunLike.congr_fun hl (f.rangeRestrict x))))

variable {s k : ℕ} {S : SideInfo s} {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

private noncomputable def zeroPad {m : ℕ} (_h : k ≤ m) : Block k →ₗ[ℝ] Block m :=
  LinearMap.pi fun j => if hj : j.val < k then LinearMap.proj ⟨j.val,hj⟩ else 0

private theorem pad_apply {m : ℕ} (h : k ≤ m) (x : Block k) (i : Fin k) :
    zeroPad h x (Fin.castLE h i) = x i := by simp [zeroPad,LinearMap.pi_apply,i.isLt]

set_option maxHeartbeats 1300000 in
theorem extract_index_linear {V : Type} {A : SideGraph V} (e : V ≃ Fin s)
    (g : Linear (indexDAG (numberedSide A e)) d b)
    (hg : Exact (indexDAG (numberedSide A e)) univ (fun v => g v))
    (hk : ∀ i, k ≤ d i) :
    ∃ f : GraphLinearIndexCode A k (b 0), GraphLinearExact f := by
  let G := indexDAG (numberedSide A e)
  let F : Analog G d b := fun v => g v
  let P : (V → Block k) →ₗ[ℝ] Source d :=
    LinearMap.pi fun i => (zeroPad (hk i)).comp (LinearMap.proj (e.symm i))
  let bx : (V → Block k) →ₗ[ℝ] (∀ i : G.raw 0, Block (d i)) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp P
  let send : (V → Block k) →ₗ[ℝ] Block (b 0) := (g 0).toLinearMap.comp (bx.prod 0)
  have h0 (x) : run G F (P x) 0 = send x := by
    rw [run_ports]
    apply congrArg (F 0)
    apply Prod.ext
    · rfl
    · funext w
      have h := w.property
      simp [G,indexDAG] at h
  let side (v : V) : (V → Block k) →ₗ[ℝ] ((i : A v) → Block k) :=
    LinearMap.pi fun j => LinearMap.proj j.val
  have recov (v : V) (x y : V → Block k) (h : (send.prod (side v)) x = (send.prod (side v)) y) :
      x v = y v := by
    have hw : send x = send y := congrArg Prod.fst h
    let i := e v
    have hi : G.demand i.succ = some i := by simp [G,indexDAG]
    have hports : ports G i.succ (P x) (run G F (P x)) =
        ports G i.succ (P y) (run G F (P y)) := by
      apply Prod.ext
      · funext w
        have hs : w.val ∈ (A v).map e.toEmbedding := by
          simpa [G,i,indexDAG,numberedSide] using w.property
        obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hs
        have hj' : x j = y j := congrFun (congrArg Prod.snd h) ⟨j,hj⟩
        change P x w.val = P y w.val
        rw [← he]
        simp [P,hj']
      · funext w
        have he : w.val = 0 := by simpa [G,indexDAG] using w.property
        change run G F (P x) w.val = run G F (P y) w.val
        rw [he,h0,h0,hw]
    have hrun : run G F (P x) i.succ = run G F (P y) i.succ := by
      rw [run_ports,run_ports G F (P y),hports]
    change Exact G univ F at hg
    rw [hg _ (fun _ _ => trivial) _ _ hi,hg _ (fun _ _ => trivial) _ _ hi] at hrun
    funext l
    let z : Fin (outputDim G d b i.succ) :=
      Fin.cast (by simp [outputDim,hi]) (Fin.castLE (hk i) l)
    have h' := congrFun hrun z
    simpa [wanted,z,P,i,pad_apply] using h'
  choose dec hdec using fun v => linear_recover (send.prod (side v)) (LinearMap.proj v) (recov v)
  exact ⟨⟨send,dec⟩,fun x v => hdec v x⟩

theorem fano_linear_ray (q : ℕ) {c : ℝ}
    (hz : ray (fanoIndex q) 1 c ∈ LinearRegion (indexDAG (fanoIndex q))) :
    ((58:ℝ)/19)^q ≤ c := by
  let S := fanoIndex q
  let G := indexDAG S
  let L := ((58:ℝ)/19)^q
  let U := {x : Rate G | ∃ i, L*x.1 i ≤ x.2 (castWire S)}
  have hclosed : IsClosed U := by
    simp only [U,Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have hsub : LinearRates G ⊆ U := by
    rintro _ ⟨D,B,N,hN,g,hg,rfl⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ D
      ⟨⟨0,by positivity⟩,Finset.mem_univ _⟩
    obtain ⟨f,hf⟩ := extract_index_linear (A := fanoPower q) (fanoNumbering q)
      g hg (fun j => hi j (Finset.mem_univ _))
    refine ⟨i,?_⟩
    change L*((D i:ℝ)/N) ≤ (B 0:ℝ)/N
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (fanoPower_linear_width_lower q f hf) hN.le
  obtain ⟨i,h⟩ := closure_minimal hsub hclosed hz
  change L*1 ≤ c at h
  exact (mul_one L).symm.trans_le h

theorem fano_exact_full (q : ℕ) {K : Set ℝ} (hne : K.Nonempty) (hc : IsCompact K)
    (hd : assouadDim K = 1) {c : ℝ}
    (hz : c ∈ symmetricCosts (fanoIndex q) (ExactRegion (indexDAG (fanoIndex q)) K)) :
    ((58:ℝ)/19)^q ≤ c := by
  rw [dimension_one_region _ hne hc hd] at hz
  exact fano_linear_ray q hz

#print axioms Network.Source.extract_index_linear
#print axioms Network.Source.fano_exact_full
end Network.Source
