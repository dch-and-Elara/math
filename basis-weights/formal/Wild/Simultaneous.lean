import Wild.Lift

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

def Optimal (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) :=
  ∀ y : Fin j → V, finrank K (frame L y) ≤ finrank K (frame L x)

def Best (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) :=
  Optimal L x ∧ ∀ y : Fin j → V, Optimal L y →
    finrank K (range (bigTest L y)) ≤ finrank K (range (bigTest L x))

theorem chooseBest (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    [FiniteDimensional K L] (V : Submodule K E) (j : ℕ) :
    ∃ x : Fin j → V, Best L x := by
  obtain ⟨x,_,hx⟩ := maxNat (fun _ : Fin j → V => True) (fun y => finrank K (frame L y))
    (fun y _ => (frame L y).finrank_le) ⟨0,trivial⟩
  exact maxNat (Optimal L) (fun y => finrank K (range (bigTest L y)))
    (fun y _ => (range (bigTest L y)).finrank_le) ⟨x,fun y => hx y trivial⟩

theorem liftDir {x : Fin j → V} (hx : Best L x)
    {p : L × (V →ₗ[K] (Fin j → L))} (hp : bigTest L x p = 0) (i : Fin j) (v : V) :
    ∃ d : L, ∀ w : V, p.2 w i • (v:E) - d • (w:E) ∈ frame L x := by
  have hh : ∀ᶠ t : K in cofinite, finrank K (range (bigTest L x + t • dir L i v)) ≤
      finrank K (range (bigTest L x)) := by
    filter_upwards [lowerRank (test L x) (V.mkQ.comp (inc i v L))] with t ht
    rw [← testStep] at ht
    rw [← bigStep]
    apply hx.2
    intro y
    refine (hx.1 y).trans ?_
    rw [fdim, fdim]
    exact Nat.add_le_add_left ht _
  obtain ⟨⟨d,f⟩,he⟩ := direction_maps_ker_to_range _ _ hh hp
  refine ⟨-d, fun w => inFrame.mpr ⟨f w, ?_⟩⟩
  have he' := LinearMap.congr_fun he w
  rw [bigEval, dirEval, map_sub, map_neg] at he'
  change V.mkQ (d • (w:E)) - V.mkQ (comb L x (f w)) = _ at he'
  rw [neg_smul, sub_neg_eq_add, map_add]
  change V.mkQ (comb L x (f w)) = _
  rw [sub_eq_iff_eq_add] at he'
  rw [he']
  abel

theorem simultaneous {x : Fin j → V} (hx : Best L x)
    (hd : finrank K L ∣ finrank K (frame L x))
    {c : L} (hc : c ∈ scalars L (frame L x)) (w : V) :
    ∃ a : Fin j → L, (∀ i, a i ∈ scalars L (frame L x)) ∧
      c • (w:E) - comb L x a ∈ V := by
  classical
  let W := frame L x
  obtain ⟨f,hf⟩ := liftCoeffs x hc
  refine ⟨f w,fun i => ?_, ?_⟩
  · choose d hd' using liftDir hx hf i
    have decomp (u : E) : ∃ z : V, ∀ c : L, u ∈ W → c • (u - (z:E)) ∈ W := by
      by_cases h : u ∈ W
      · obtain ⟨z,hz,_,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
        refine ⟨⟨z,hz⟩, fun c _ => ?_⟩
        change c • (z + comb L x a - z) ∈ W
        rw [add_sub_cancel_left]
        exact inRay x c a
      · exact ⟨0,fun _ hh => (h hh).elim⟩
    choose z hz using decomp
    have he (u v : E) (hu : u ∈ W) (hv : v ∈ W) :
        f (z u) i • v - d (z v) • u ∈ W := by
      have h := W.add_mem (hd' (z v) (z u))
        (W.sub_mem (hz v (f (z u) i) hv) (hz u (d (z v)) hu))
      simp only [smul_sub] at h
      convert h using 1
      abel
    have hh : f (z w) i ∈ scalars L W :=
      crossed (f := fun v => d (z v)) (g := fun u => f (z u) i) hd
        (fun u hu v hv => he u v hu hv) w (Submodule.mem_sup_left w.property)
    apply stabilizes
    intro v
    have ht := hd' v w
    have ht' := W.add_mem (hz w (d v) (Submodule.mem_sup_left w.property))
      ((W.sub_mem_iff_left (acts hh (show (v:E) ∈ W from Submodule.mem_sup_left v.property))).mp
        (W.neg_mem_iff.mp (by rw [neg_sub]; exact hd' v (z w))))
    rw [smul_sub, sub_add_cancel] at ht'
    exact (W.sub_mem_iff_left ht').mp ht
  · have he := LinearMap.congr_fun hf w
    rw [bigEval, LinearMap.zero_apply] at he
    exact (Submodule.Quotient.mk_eq_zero V).mp he

end Wild
