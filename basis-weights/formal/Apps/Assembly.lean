import Apps.Corank
import Apps.Coverage
import Apps.Represented
import Apps.Sigma
import Apps.ManyKneser

/-! Closure under finite sums, allowing different reasons for each component. -/
open Set Journal.Weights
open scoped Pointwise
namespace SS3

variable {E F G : Type*} [AddCommGroup G]

/-- A list system that satisfies the aperiodic bound in every quotient
where its image is aperiodic. -/
structure StableFamily (M : Matroid E) (W : E → Set G) : Prop where
  valid : Valid W
  finite : ∀ e, (W e).Finite
  fine : ∀ K : AddSubgroup G, Aperiodic (sums M (project (QuotientAddGroup.mk' K) W)) →
    FineBound M (project (QuotientAddGroup.mk' K) W)

variable {M : Matroid E} {W : E → Set G}

theorem StableFamily.bound (h : StableFamily M W) : Bound M W :=
  bound_of_projected M W (h.fine _ (projected_aperiodic M W))

variable [Finite E]

theorem StableFamily.rank_three (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (hr : rank M ≤ 3) : StableFamily M W :=
  ⟨hv,hf,fun _ ha => fine_of_aperiodic_bound ha
    (rank_three_abelian M _ (hv.project _) (fun e => (hf e).image _) hr)⟩

theorem StableFamily.singleton (w : E → G) (hr : rank M ≤ 3 ∨ rank M✶ ≤ 5) :
    StableFamily M (fun e => {w e}) := by
  refine ⟨fun e => singleton_nonempty _,fun e => finite_singleton _,fun K ha => ?_⟩
  apply fine_of_aperiodic_bound ha
  have he : project (QuotientAddGroup.mk' K) (fun e => {w e}) =
      (fun e => {QuotientAddGroup.mk' K (w e)}) := by funext e; exact image_singleton
  rw [he]
  exact singleton_bound_rank_or_corank M _ hr

theorem StableFamily.represented {k : Type*} [Field k] [CharZero k] {r : ℕ}
    {v : E → Fin r → k} (h : ColumnRealization M v)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) : StableFamily M W :=
  ⟨hv,hf,fun _ ha => fine_of_aperiodic_bound ha (h.bound_project W _ hf hv)⟩

theorem StableFamily.small_mass [Finite G] (hv : Valid W) (hm : mass M W ≤ rank M + 5) :
    StableFamily M W := by
  refine ⟨hv,fun _ => Set.toFinite _,fun K ha => ?_⟩
  apply fine_of_aperiodic_bound ha
  apply bound_small_excess M _ (hv.project _) (fun _ => Set.toFinite _)
  exact (mass_map_le M _ _).trans ((mass_map_le M W _).trans hm)

theorem StableFamily.sum [Finite F] {N : Matroid F} {V : F → Set G}
    (h : StableFamily M W) (k : StableFamily N V) :
    StableFamily (M.sum N) (sumWeights W V) := by
  refine ⟨?_,?_,fun K ha => ?_⟩
  · rintro (e|f)
    · exact h.valid e
    · exact k.valid f
  · rintro (e|f)
    · exact h.finite e
    · exact k.finite f
  rw [project_sumWeights,sums_directSum] at ha
  let q := QuotientAddGroup.mk' K
  have hw e := (h.finite e).image q
  have hv e := (k.finite e).image q
  have hl := h.fine K (periods_subleft ha)
  have hr := k.fine K (periods_subright ha)
  have ht := kneser_finite_sets _ _ (sums_nonempty M _ (h.valid.project q))
    (sums_nonempty N _ (k.valid.project q)) (sums_finite_of_lists _ _ hw)
    (sums_finite_of_lists _ _ hv) ha
  unfold FineBound at *
  rw [project_sumWeights, sums_directSum, rank_directSum, mass_directSum_infinite M N (project q W) (project q V) hw hv]
  dsimp only [q] at ht ⊢
  omega

variable {ι : Type*} {D : ι → Type*} [Fintype ι] [∀ i, Finite (D i)]

theorem StableFamily.sigma {N : (i : ι) → Matroid (D i)} {V : (i : ι) → D i → Set G}
    (h : ∀ i, StableFamily (N i) (V i)) :
    StableFamily (Matroid.sigma N) (sigmaWeights V) := by
  refine ⟨fun e => (h e.1).valid e.2,fun e => (h e.1).finite e.2,fun K ha => ?_⟩
  rw [project_sigmaWeights, sums_sigma] at ha
  let q := QuotientAddGroup.mk' K
  let U i := project q (V i)
  let T i := sums (N i) (U i)
  have hf (i : ι) (e : D i) : (U i e).Finite := ((h i).finite e).image q
  have ht := kneser_finset Finset.univ T (fun i => sums_finite_of_lists _ _ (hf i))
    (fun i => sums_nonempty _ _ ((h i).valid.project q)) ha
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i hi =>
    show 1 + mass (N i) (U i) ≤ (T i).ncard + rank (N i) from
      (h i).fine K (aperiodic_of_mem_finset_sum _ T ha hi))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hs
  unfold FineBound
  rw [project_sigmaWeights, sums_sigma, rank_sigma, mass_sigma_infinite _ _ hf]
  change 1 + ∑ i, mass (N i) (U i) ≤ (∑ i, T i).ncard + ∑ i, rank (N i)
  omega

theorem bound_sigma_rank_three (N : (i : ι) → Matroid (D i)) (V : (i : ι) → D i → Set G)
    (hv : ∀ i, Valid (V i)) (hf : ∀ i e, (V i e).Finite) (hr : ∀ i, rank (N i) ≤ 3) :
    Bound (Matroid.sigma N) (sigmaWeights V) :=
  (StableFamily.sigma (fun i => StableFamily.rank_three (hv i) (hf i) (hr i))).bound

end SS3
