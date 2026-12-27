import Forests.Assembly

namespace Journal.Forests.Numbering

open LabelledGraph

variable {V W V' W' E E' I : Type}

/-- Change vertex and edge names by explicit bijections. -/
def rename (G : LabelledGraph V E) (v : V ≃ V') (l : E ≃ E') : LabelledGraph V' E' :=
  ⟨fun e => Prod.map v v (G.ends (l.symm e))⟩

variable (G : LabelledGraph V E) (v : V ≃ V') (l : E ≃ E')

theorem adj_iff (s : E' → Prop) (a b : V) :
    (rename G v l).Adj s (v a) (v b) ↔ G.Adj (fun e => s (l e)) a b := by
  simp only [Adj, rename, Equiv.apply_eq_iff_eq, Prod.map_fst, Prod.map_snd]
  constructor
  · rintro ⟨e, he, hh⟩
    exact ⟨l.symm e, by simpa, hh⟩
  · rintro ⟨e, he, hh⟩
    exact ⟨l e, he, by simpa⟩

theorem forest_iff (s : E' → Prop) :
    (rename G v l).Forest s ↔ G.Forest (fun e => s (l e)) := by
  have hf (e : E) :
      (rename G v l).ends (l e) = Prod.map v v (G.ends e) := by simp [rename]
  constructor
  · intro h
    exact forest_of_map v l (fun _ _ _ _ he => l.injective he) hf (fun _ h => h) h
  · intro h
    exact forest_of_map v.symm l.symm (fun _ _ _ _ he => l.symm.injective he)
      (fun e => by simp [rename, Prod.map]) (fun e he => by simpa) h

variable (H : LabelledGraph W E) (w : W ≃ W')

theorem colouring_iff (c : Nat) :
    (rename G v l).Colouring (rename H w l) c ↔ G.Colouring H c := by
  constructor
  · rintro ⟨col, hc⟩
    exact ⟨fun e => col (l e), fun i => ⟨(forest_iff G v l _).mp (hc i).1,
      (forest_iff H w l _).mp (hc i).2⟩⟩
  · rintro ⟨col, hc⟩
    refine ⟨fun e => col (l.symm e), fun i => ⟨(forest_iff G v l _).mpr ?_,
      (forest_iff H w l _).mpr ?_⟩⟩
    · simpa using (hc i).1
    · simpa using (hc i).2

theorem exactColouring {c : Nat} (h : G.ExactColouring H c) :
    (rename G v l).ExactColouring (rename H w l) c :=
  ⟨(colouring_iff G v l H w c).mpr h.1, fun m hm => h.2 m ((colouring_iff G v l H w m).mp hm)⟩

theorem simple (h : G.Simple) : (rename G v l).Simple := by
  constructor
  · intro e he
    exact h.1 _ (v.injective he)
  · intro e f hf
    apply l.symm.injective
    apply h.2
    rcases hf with hh | hh
    · exact Or.inl (Prod.ext (v.injective (congrArg Prod.fst hh))
        (v.injective (congrArg Prod.snd hh)))
    · exact Or.inr (Prod.ext (v.injective (congrArg Prod.fst hh))
        (v.injective (congrArg Prod.snd hh)))

theorem connected (alive : V' → Prop) (h : G.ConnectedOn (fun a => alive (v a))) :
    (rename G v l).ConnectedOn alive := by
  intro a b ha hb
  obtain ⟨a, rfl⟩ := v.surjective a
  obtain ⟨b, rfl⟩ := v.surjective b
  exact (h a b ha hb).map v (fun hu => ⟨(adj_iff G v l _ _ _).mpr hu.1, hu.2⟩)

theorem twoConnected (h : G.TwoConnected) : (rename G v l).TwoConnected := by
  obtain ⟨⟨a, b, c, hab, hac, hbc⟩, hu, hd⟩ := h
  refine ⟨⟨v a, v b, v c, fun h => hab (v.injective h),
    fun h => hac (v.injective h), fun h => hbc (v.injective h)⟩, connected G v l _ hu, ?_⟩
  intro z
  obtain ⟨z, rfl⟩ := v.surjective z
  exact connected G v l _ (by simpa using hd z)

theorem underlyingIso (h : UnderlyingIso G H) : UnderlyingIso (rename G v l) (rename H w l) := by
  obtain ⟨iso, hiso⟩ := h
  refine ⟨v.symm.trans (iso.trans w), ?_⟩
  intro a b
  obtain ⟨a, rfl⟩ := v.surjective a
  obtain ⟨b, rfl⟩ := v.surjective b
  simpa using (adj_iff G v l (fun _ => True) a b).trans
    ((hiso a b).trans (adj_iff H w l (fun _ => True) (iso a) (iso b)).symm)

section Fractional

variable [Fintype I]

noncomputable def mapCover (C : FractionalCover G H I) :
    FractionalCover (rename G v l) (rename H w l) I where
  labels i := (C.labels i).map l.toEmbedding
  weight := C.weight
  nonneg := C.nonneg
  forest i := by
    have hm (e : E) : l e ∈ (C.labels i).map l.toEmbedding ↔ e ∈ C.labels i := by simp
    exact ⟨(forest_iff G v l _).mpr (forest_mono (C.forest i).1 (fun e => (hm e).mp)),
      (forest_iff H w l _).mpr (forest_mono (C.forest i).2 (fun e => (hm e).mp))⟩
  covers f := by
    obtain ⟨e, rfl⟩ := l.surjective f
    convert C.covers e using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : e ∈ C.labels i <;> simp [coverWeight, he]

theorem rename_cancel :
    rename (rename G v l) v.symm l.symm = G := by
  cases G
  simp [rename, Prod.map]

theorem fractionalExact {q : ℝ} (h : FractionalExact G H q) :
    FractionalExact (rename G v l) (rename H w l) q := by
  constructor
  · obtain ⟨J, hJ, C, hC⟩ := h.1
    exact ⟨J, hJ, mapCover G v l H w C, hC⟩
  · rintro c ⟨J, hJ, C, hC⟩
    apply h.2 c
    have hc : FractionalFeasible (rename (rename G v l) v.symm l.symm)
        (rename (rename H w l) w.symm l.symm) c :=
      ⟨J, hJ, mapCover _ v.symm l.symm _ w.symm C, hC⟩
    simpa only [rename_cancel] using hc

end Fractional

end Journal.Forests.Numbering
