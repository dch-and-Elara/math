import Article.Dominance

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 930000
variable {I B P G : Type} [Fintype P] [AddCommGroup G] {R K : Finset I}
    {μ : P → ℕ} {S : Finset (Word I B)} {f : Word I B → G}

def pin (S : Finset (Word I B)) (K : Finset I) (x : Word I B) :=
  S.filter fun y => ∀ i∈K, y i=x i

@[simp] theorem mem_pin {x y} : y ∈ pin S K x ↔ y ∈ S ∧ ∀ i∈K, y i=x i := mem_filter

theorem pin_const (h : frozen R S) (K : Finset I) (x) :
    frozen (R \ K) (pin S K x) := by
  intro u hu v hv i e
  obtain ⟨a,b⟩ := mem_pin.mp hu
  obtain ⟨c,d⟩ := mem_pin.mp hv
  by_cases m : i ∈ K
  · exact (b _ m).trans (d _ m).symm
  exact h _ a _ c _ (fun k => e (mem_sdiff.mpr ⟨k,m⟩))

def Marginals (S : Finset (Word I B)) (f : Word I B → G) (d : ℕ) :=
  ∀ K : Finset I, K.card < d → ∀ x, ∑ y ∈ pin S K x, f y = 0

theorem total (r : Finset I) {c : I → ℕ} (cov : ∀ i∈r, c i=0)
    {x y : Word I B} (same : content r x = content r y) :
    table r c x = table r c y := by
  funext t b
  have e (z : Word I B) : table r c z t b = if 0=t then content r z b else 0 := by
    rw [table,content]
    by_cases h : 0=t
    · rw [ite_eq_left h]
      exact sum_congr rfl fun i hi => by rw [cov _ hi];simp [h]
    rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => by rw [cov _ hi];simp [h]
  rw [e,e y,same]

variable [Fintype I]

theorem compression (w : Valid R μ S f) {a : ℕ}
    (k : budget μ a + K.card < R.card) (x : Word I B) :
    Narrow (R \ K) a (pin S K x) f := by
  intro c e
  let d := fun i => if i ∈ K then a + Compress.tag I i else c i
  have nc (i) (m : i∈R \ K) : d i=c i := ite_eq_right (mem_sdiff.mp m).2
  have sm : Forbidden R μ d := by
    have inc : R \ K ⊆ R.filter (fun i => d i ∈ range a) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1,mem_range.mpr (by rw [nc _ hi];exact e _ hi)⟩
    refine ⟨range a,?_⟩
    rw [card_range]
    have j := card_le_card inc
    have l := card_le_card (show R ⊆ R \ K ∪ K by intro i hi; simp [hi])
    have t := card_union_le (R \ K) K
    omega
  have freeze {y z} (hy : y∈S) (hz : z∈S) (t : table R d y=table R d z)
      (i) (hi : i∈K) : y i=z i := by
    by_cases u : i ∈ R
    · apply same_table_one u _ t
      intro j hj eq
      by_cases v : j∈K
      · simp only [d,v,hi,ite_true,add_right_inj] at eq
        exact Compress.inj_tag I eq
      have h := e j (mem_sdiff.mpr ⟨hj,v⟩)
      simp only [d,v,hi,ite_true,ite_false] at eq
      omega
    exact w.const _ hy _ hz i u
  have sameOn {y z : Word I B} (t : table R d y=table R d z) :
      table (R \ K) c y = table (R \ K) c z := by
    funext j b
    by_cases l : j < a
    · have cut (p : Word I B) : table (R \ K) c p j b = table R d p j b := by
        unfold table
        rw [sdiff_eq_filter,sum_filter]
        refine sum_congr rfl fun i hi => ?_
        by_cases m : i∈K
        · have n : a+Compress.tag I i ≠ j := by omega
          simp [d,m,n]
        simp [d,m]
      rw [cut,t,cut]
    have u (p : Word I B) : table (R \ K) c p j b = 0 := by
      apply sum_eq_zero
      intro i hi
      have h : c i ≠ j := ne_of_lt (lt_of_lt_of_le (e i hi) (le_of_not_gt l))
      simp [h]
    rw [u,u]
  intro v
  rw [pin,filter_filter]
  have h := fiber_sum (w.check _ sm) (fun y => (∀ i ∈ K, y i=x i) ∧ table (R \ K) c y=table (R \ K) c v)
  refine Eq.trans ?_ (h ?_)
  · exact congrArg (fun t => ∑ y ∈ t, f y) (by ext; simp)
  intro y hy z hz t
  exact and_congr (forall_congr' fun i => forall_congr' fun hi =>
    by rw [freeze hy hz t _ hi]) (by rw [sameOn t])

end
end Multislice
