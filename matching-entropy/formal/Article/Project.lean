import Article.Comparison
import Article.Glue

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype E] [Fintype K] {x : E→ℝ} {π : E→K} {T : Family K} {q : T→ℝ}

namespace Net
variable {U : Type} {G : Net V E} {C : Net U K}

/-- Identifying parallel labels and embedding the result into an
    optional larger edge set. The vertex map preserves every star. -/
structure Map (G : Net V E) (C : Net U K) (π : E→K) (f : V→U) : Prop where
  range : ∀ v∈G.verts,f v∈C.verts
  onto : ∀ w∈C.verts,∃ v∈G.verts,f v=w
  incidence : ∀ v∈G.verts,∀ e∈G.live, (π e∈C.star (f v) ↔ e∈G.star v)

namespace Map
variable {f : V→U} (b : G.Map C π f)
include b
omit [Fintype E] [Fintype K] in
theorem inj {M} (h : G.Perfect M) : Set.InjOn π ↑M := by
  intro e he i hi a
  obtain ⟨v,hv,g⟩ := (G.live_iff _).mp (h.1 he)
  have t : i∈G.star v := (b.incidence v hv i (h.1 hi)).mp
    (a ▸ (b.incidence v hv e (h.1 he)).mpr g)
  obtain ⟨j,jh⟩ := card_eq_one.mp (h.2 v hv)
  have aux : ∀ u∈M∩G.star v,u=j := by simp [jh]
  exact (aux _ (mem_inter.mpr ⟨he,g⟩)).trans (aux _ (mem_inter.mpr ⟨hi,t⟩)).symm

omit [Fintype E] [Fintype K] in
theorem preserves {M} (h : M⊆G.live) (u : Set.InjOn π ↑M) {v} (a : v∈G.verts) :
    (M.image π ∩ C.star (f v)).card = (M∩G.star v).card := by
  have e : M.image π ∩ C.star (f v)=(M∩G.star v).image π := by
    ext i
    simp only [mem_inter,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,w⟩
      exact ⟨j,⟨hj,(b.incidence v a _ (h hj)).mp w⟩,rfl⟩
    rintro ⟨j,⟨hj,q⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,(b.incidence v a _ (h hj)).mpr q⟩
  rw [e,card_image_iff.mpr (u.mono (by simp))]

omit [Fintype E] [Fintype K] in
theorem send (m : G.states) : m.val.image π∈C.states := by
  have k := G.valid m
  rw [state]
  constructor
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨v,a,g⟩ := (G.live_iff _).mp (k.1 he)
    exact C.star_sub (b.range v a) ((b.incidence v a _ (k.1 he)).mpr g)
  intro w hw
  obtain ⟨v,a,rfl⟩ := b.onto w hw
  rw [b.preserves k.1 (b.inj k) a,k.2 v a]

omit [Fintype E] [Fintype K] in
theorem receive (j : Draw C.states E) (u : Compatible π j) (k : ∀ i,j.2 i∈G.live) :
    output j∈G.states := by
  have z : output j ⊆ G.live := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact k i
  have r : Set.InjOn π ↑(output j) := by
    intro e he t ht a
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨l,_,rfl⟩ := mem_image.mp ht
    rw [u i,u l] at a
    rw [Subtype.ext a]
  rw [state]
  refine ⟨z,fun v hv => ?_⟩
  rw [←b.preserves z r hv,u.invert]
  exact (C.valid _).2 _ (b.range v hv)

def project (m : G.states) : C.states := ⟨m.val.image π,b.send m⟩

omit [Fintype K] in
theorem projection (p : G.states→ℝ) :
    mean C.states (push p b.project) = push (mean G.states p) π := by
  ext i
  rw [point,push_sum p b.project (fun m => coord m.val i),push]
  simp only [point]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [←Finset.mul_sum]
  have r : ((univ.filter (fun e => π e=i)).filter (fun e => e∈m.val)) =
      m.val.filter (fun e => π e=i) := by ext;simp;tauto
  simp only [project,coord,←sum_filter,r,sum_const,nsmul_eq_mul,mul_one]
  by_cases c : i∈m.val.image π
  · obtain ⟨e,he,rfl⟩ := mem_image.mp c
    have d : m.val.filter (fun t => π t=π e)={e} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => b.inj (G.valid m) h.1 he h.2,by rintro rfl;exact ⟨he,rfl⟩⟩
    simp [d,mem_image_of_mem π he]
  have d : m.val.filter (fun e => π e=i)=∅ := by
    exact not_nonempty_iff_eq_empty.mp (by
      rintro ⟨e,he⟩;exact c (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩))
  simp [c,d]


omit [Fintype K] in
theorem feasible (h : x∈hull G.states) : push x π∈hull C.states := by
  obtain ⟨p,w,rfl⟩ := h
  exact ⟨_,pushed w b.project,b.projection p⟩

theorem loss (h : x∈hull G.states) : G.D x ≤ C.D (push x π) := by
  obtain ⟨q,hq,a,y⟩ := attains _ (b.feasible h)
  have g := necessary h
  have d : Projected π x q := ⟨g.nn,hq,a⟩
  have u := (d.restore (S:=G.states) (fun j t i =>
    b.receive j t (fun e => Classical.byContradiction (fun he => i e (g.dead _ he))))).2
  rw [y] at u
  change _ + (Fsum x - Fsum (push x π)) ≤ _ at u
  unfold D;linarith

omit [Fintype E] [Fintype K] in
theorem select (m : G.states) : ∃ j : Draw C.states E,
    j.1=b.project m ∧ Compatible π j ∧ output j=m.val := by
  have a (i : (b.project m).val) : ∃ e,e∈m.val ∧ π e=i.val :=
    mem_image.mp i.property
  choose r u h using a
  refine ⟨⟨b.project m,r⟩,rfl,h,?_⟩
  change univ.image r=m.val
  ext e
  constructor
  · intro k;obtain ⟨i,_,rfl⟩ := mem_image.mp k;exact u i
  intro k
  let i : (b.project m).val := ⟨π e,mem_image_of_mem π k⟩
  exact mem_image.mpr ⟨i,mem_univ _,b.inj (G.valid m) (u i) k (h i)⟩

theorem exact_loss (h : x∈hull G.states) : G.D x = C.D (push x π) := by
  refine le_antisymm (b.loss h) ?_
  obtain ⟨p,w,rfl,g⟩ := attains _ h
  let q := push p b.project
  have a : Projected π (mean G.states p) q :=
    ⟨(necessary h).nn,pushed w _,b.projection p⟩
  choose r u l t using b.select
  have v := a.optimal w rfl r l t (by simp only [u];rfl)
  have j := below _ a.prob
  rw [a.agrees] at j
  rw [g] at v
  change _ ≤ entropy q + (Fsum _ - Fsum _) at v
  unfold D;linarith
end Map
end Net

end
end MatchingEntropy
