import Network.LexLinear
import Network.IntervalLimits

namespace Network

open Set Filter MeasureTheory Module
open scoped _root_.Topology

variable {V : Type} {s d b : ℕ} {A : Type} {S : SideGraph V}

/-- Renumber the product vertices without changing the authorized raw side sets. -/
def numberedSide (S : SideGraph V) (e : V ≃ Fin s) : SideInfo s :=
  fun i => (S (e.symm i)).map e.toEmbedding

theorem number_index_code (e : V ≃ Fin s) (f : GraphIndexCode S d b A)
    (hf : ∀ x, GraphSuccess f x) :
    ∃ g : IndexCode (numberedSide S e) d b A A, IndexExact univ g := by
  let side (i : Fin s) (j : S (e.symm i)) : ↥(numberedSide S e i) :=
    ⟨e j, Finset.mem_map.mpr ⟨j,j.property,rfl⟩⟩
  refine ⟨⟨fun x => f.send (fun v => x (e v)), fun i z =>
    f.receive (e.symm i) (z.1,fun j => z.2 (side i j))⟩, fun x _ i => ?_⟩
  exact (hf (fun v => x (e v)) (e.symm i)).trans (congrArg x (e.apply_symm_apply i))

theorem unnumber_index_code (e : V ≃ Fin s) (g : IndexCode (numberedSide S e) d b A A)
    (hg : IndexExact univ g) : ∃ f : GraphIndexCode S d b A, ∀ x, GraphSuccess f x := by
  have hside (i : V) (j : numberedSide S e (e i)) : e.symm j ∈ S i := by
    obtain ⟨k,hk,he⟩ := Finset.mem_map.mp j.property
    rw [← he]
    simpa using hk
  refine ⟨⟨fun x => g.send (fun j => x (e.symm j)), fun i z =>
    g.decode (e i) (z.1, fun j => z.2 ⟨e.symm j,hside i j⟩)⟩, fun x i => ?_⟩
  exact (hg (fun j => x (e.symm j)) (fun _ _ => trivial) (e i)).trans
    (congrArg x (e.symm_apply_apply i))

theorem graph_probability_one [Fintype V] [DecidableEq V]
    (f : GraphIndexCode S d b (Fin 2)) (hf : ∀ x, GraphSuccess f x) :
    graphSuccessProbability f = 1 := by
  classical
  have he : Finset.univ.filter (GraphSuccess f) = Finset.univ :=
    Finset.filter_true_of_mem (fun x _ => hf x)
  rw [graphSuccessProbability, he, Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

noncomputable def fanoNumbering (q : ℕ) : FanoWords q ≃ Fin (7^q) :=
  Fintype.equivFinOfCardEq (fanoWords_card q)

noncomputable def fanoIndex (q : ℕ) : SideInfo (7^q) :=
  numberedSide (fanoPower q) (fanoNumbering q)

theorem fanoPower_binary_least (q : ℕ) :
    IsLeast (IndexBinaryRegion (fanoIndex q)) ((3 : ℝ)^q) := by
  constructor
  · obtain ⟨g,hg⟩ := number_index_code (fanoNumbering q) (fanoPowerBinary q) (fanoPowerBinary_exact q)
    exact subset_closure ⟨1,3^q,by decide,g,hg,by simp⟩
  · change closure (IndexBinaryRates (fanoIndex q)) ⊆ Ici ((3 : ℝ)^q)
    apply closure_minimal _ isClosed_Ici
    rintro _ ⟨d,b,hd,g,hg,rfl⟩
    obtain ⟨f,hf⟩ := unnumber_index_code (S := fanoPower q) (fanoNumbering q) g hg
    have h := fanoPower_binary_width_lower q f (by rw [graph_probability_one f hf]; norm_num)
    exact (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr (by exact_mod_cast h)

def GraphVanishingLimits [Fintype V] [DecidableEq V] (S : SideGraph V) : Set ℝ :=
  {r | ∃ (d b : ℕ → ℕ) (f : ∀ j, GraphIndexCode S (d j) (b j) (Fin 2)),
    (∀ j, 0 < d j) ∧ Tendsto d atTop atTop ∧
    Tendsto (fun j => graphSuccessProbability (f j)) atTop (𝓝 1) ∧
    Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)}

theorem fanoPower_vanishing_least (q : ℕ) :
    IsLeast (closure (GraphVanishingLimits (fanoPower q))) ((3 : ℝ)^q) := by
  constructor
  · obtain ⟨g,hg⟩ := number_index_code (fanoNumbering q) (fanoPowerBinary q) (fanoPowerBinary_exact q)
    have hrep (j : ℕ) : ∃ f : GraphIndexCode (fanoPower q) ((j+1)*1) ((j+1)*3^q) (Fin 2),
        ∀ x, GraphSuccess f x := by
      obtain ⟨G,hG⟩ := index_parallel g hg (j+1)
      exact unnumber_index_code (fanoNumbering q) G hG
    choose f hf using hrep
    apply subset_closure
    refine ⟨fun j => (j+1)*1,fun j => (j+1)*3^q,f,fun j => by simp,?_,?_,?_⟩
    · simp only [mul_one]
      exact tendsto_add_atTop_nat 1
    · simp only [graph_probability_one (f _) (hf _), tendsto_const_nhds]
    · apply tendsto_const_nhds.congr
      intro j
      dsimp only
      rw [Nat.cast_mul, mul_one, mul_div_cancel_left₀ _ (by positivity : ((j+1 : ℕ) : ℝ) ≠ 0)]
      simp
  · change closure (GraphVanishingLimits (fanoPower q)) ⊆ Ici ((3 : ℝ)^q)
    apply closure_minimal _ isClosed_Ici
    rintro r ⟨d,b,f,hd,_,hs,hr⟩
    exact fanoPower_vanishing_rate_lower q d b hd f hs hr

theorem fanoPower_decoder_interval_least (q : ℕ) :
    IsLeast (closure (IndexDecoderLimits (fanoIndex q)
      (fun f => IndexExact (Icc 0 1) f))) ((3 : ℝ)^q) := by
  rw [decoder_only_interval_limits]
  exact fanoPower_binary_least q

theorem fanoPower_decoder_ae_least (q : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ.support = Icc 0 1) :
    IsLeast (closure (IndexDecoderLimits (fanoIndex q)
      (fun f => IndexAEExact μ f))) ((3 : ℝ)^q) := by
  rw [decoder_only_interval_ae_limits _ hμ]
  exact fanoPower_binary_least q

#print axioms Network.fanoPower_binary_least
#print axioms Network.fanoPower_vanishing_least
#print axioms Network.fanoPower_decoder_interval_least
#print axioms Network.fanoPower_decoder_ae_least

end Network
