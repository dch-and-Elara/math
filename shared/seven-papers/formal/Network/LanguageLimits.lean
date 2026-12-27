import Network.LanguageBoxes

namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology NNReal
noncomputable section

/-- Arzelà–Ascoli on a compact domain with a common compact range.
No graph, topology or dimension restriction of a network occurs here. -/
def Ascoli (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∀ (A : Set X) (B : Set Y), IsCompact A → A.Nonempty → IsCompact B →
    ∀ (K : ℝ≥0) (f : ℕ → X → Y), (∀ n, LipschitzOnWith K (f n) A) →
    (∀ n, MapsTo (f n) A B) →
    ∃ (k : ℕ → ℕ) (g : X → Y), StrictMono k ∧ LipschitzOnWith K g A ∧
      TendstoUniformlyOn (fun n => f (k n)) g atTop A

def Near {X : Type} [MetricSpace X] (A B : Set X) (r : ℝ) :=
  ∀ x ∈ A, ∃ y ∈ B, dist x y < r

def Limit {X : Type} [MetricSpace X] (A : ℕ → Set X) (B : Set X) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Near (A j) B ε ∧ Near B (A j) ε

def graphOn {X Y : Type} (A : Set X) (f : X → Y) : Set (X × Y) :=
  (fun x => (x,f x)) '' A

theorem graph_limit {X Y : Type} [MetricSpace X] [MetricSpace Y] {A : Set X}
    {F : ℕ → X → Y} {g : X → Y} (h : TendstoUniformlyOn F g atTop A) :
    Limit (fun n => graphOn A (F n)) (graphOn A g) := by
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with n hn
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,by simpa [Prod.dist_eq,dist_comm (F n x)] using hn x hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,by simpa [Prod.dist_eq] using hn x hx⟩

/-- Hausdorff limits of compact members of a fixed definable family;
the graph restriction and total extension are elementary closure rules. -/
structure CompactGraphs (D : FormatDefinability) (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop where
  graph : ∀ {m} (f : Block m → X → Y) (A : Set X), D.Rel A →
    D.Map (fun z : Block m × X => f z.1 z.2) →
    D.Rel {z : Block m × X × Y | z.2 ∈ graphOn A (f z.1)}
  hausdorff : ∀ {m} (E : Block m → Set (X × Y)),
    D.Rel {z : Block m × X × Y | z.2 ∈ E z.1} →
    ∀ (a : ℕ → Block m) (B : Set (X × Y)), (∀ n, IsCompact (E (a n))) →
    (∀ n, (E (a n)).Nonempty) → IsCompact B → B.Nonempty →
    Limit (fun n => E (a n)) B → D.Rel B
  extend : ∀ (A : Set X) (g : X → Y), D.Rel (graphOn A g) →
    ∃ f : X → Y, D.Map f ∧ EqOn f g A

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}

lemma compact_graph {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {A : Set X} {K : ℝ≥0} {g : X → Y} (ha : IsCompact A) (h : LipschitzOnWith K g A) :
    IsCompact (graphOn A g) := ha.image_of_continuousOn (continuousOn_id.prodMk h.continuousOn)

theorem one_gate {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (ar : Ascoli X Y) (cg : CompactGraphs D X Y)
    (A : Set X) (B : Set Y) (da : D.Rel A) (ca : IsCompact A) (ne : A.Nonempty)
    (cb : IsCompact B) (K : ℝ≥0) (f : Block m → X → Y)
    (definable : D.Map (fun z : Block m × X => f z.1 z.2))
    (p : ℕ → Block m) (lip : ∀ n, LipschitzOnWith K (f (p n)) A)
    (rng : ∀ n, MapsTo (f (p n)) A B) :
    ∃ (k : ℕ → ℕ) (g : X → Y), StrictMono k ∧ D.Map g ∧ LipschitzOnWith K g A ∧
      TendstoUniformlyOn (fun n => f (p (k n))) g atTop A := by
  obtain ⟨k,g,hk,hg,lim⟩ := ar A B ca ne cb K _ lip rng
  have dlim := cg.hausdorff (fun t => graphOn A (f t)) (cg.graph f A da definable)
    (p ∘ k) _ (fun i => compact_graph ca (lip _)) (fun _ => ne.image _) (compact_graph ca hg)
    (ne.image _) (graph_limit lim)
  obtain ⟨h,dh,hh⟩ := cg.extend A g dlim
  refine ⟨k,h,hk,dh,?_,?_⟩
  · intro x hx y hy
    rw [hh hx,hh hy]
    exact hg hx hy
  · rw [Metric.tendstoUniformlyOn_iff] at lim ⊢
    intro ε he
    filter_upwards [lim ε he] with i hi x hx
    rw [hh hx]
    exact hi x hx

theorem diagonal (P : Fin n → (ℕ → ℕ) → Prop)
    (pick : ∀ v k, StrictMono k → ∃ j : ℕ → ℕ, StrictMono j ∧ P v (k ∘ j))
    (mono : ∀ v k j, StrictMono j → P v k → P v (k ∘ j)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ v, P v k := by
  have aux (S : Finset (Fin n)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ v ∈ S, P v k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert v S _ ih =>
      obtain ⟨k,hk,h⟩ := ih
      obtain ⟨j,hj,hv⟩ := pick v k hk
      refine ⟨k ∘ j,hk.comp hj,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      · exact mono _ _ _ hj (h w hw)
  simpa using aux Finset.univ

end
#print axioms one_gate
#print axioms diagonal
end Network.Language
