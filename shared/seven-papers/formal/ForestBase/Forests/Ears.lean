import Forests.Graph

namespace Journal.Forests

open LabelledGraph

abbrev EarVertex (V W : Type) := (V ⊕ W) ⊕ Fin 2
abbrev EarLabel (E : Type) := (E ⊕ E) ⊕ (Fin 2 × Bool)

def leftVertex (v : V) : EarVertex V W := .inl (.inl v)
def rightVertex (v : W) : EarVertex V W := .inl (.inr v)
def leftLabel (e : E) : EarLabel E := .inl (.inl e)
def rightLabel (e : E) : EarLabel E := .inl (.inr e)
def earLabel (i : Fin 2) (h : Bool) : EarLabel E := .inr (i, h)

def glue (G : LabelledGraph V E) (H : LabelledGraph W E) (g : Fin 2 → V) (h : Fin 2 → W) :
    LabelledGraph (EarVertex V W) (EarLabel E) where
  ends
    | .inl (.inl e) => Prod.map leftVertex leftVertex (G.ends e)
    | .inl (.inr e) => Prod.map rightVertex rightVertex (H.ends e)
    | .inr (i, false) => (leftVertex (g i), .inr i)
    | .inr (i, true) => (.inr i, rightVertex (h i))

def swapVertex : EarVertex V W → EarVertex W V
  | .inl (.inl v) => rightVertex v
  | .inl (.inr w) => leftVertex w
  | .inr i => .inr i

def swapEdge : EarLabel E → EarLabel E
  | .inl (.inl e) => rightLabel e
  | .inl (.inr e) => leftLabel e
  | .inr (i, h) => earLabel i (!h)

theorem swapVertex_inv (v : EarVertex V W) : swapVertex (swapVertex v) = v := by
  rcases v with (v | w) | i <;> rfl

theorem swapEdge_inv (e : EarLabel E) : swapEdge (swapEdge e) = e := by
  rcases e with (e | e) | ⟨i, b⟩
  · rfl
  · rfl
  · cases b <;> rfl

theorem glue_swap_ends (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (e : EarLabel E) :
    let uv := Prod.map swapVertex swapVertex ((glue G H g h).ends e)
    (glue H G h g).ends (swapEdge e) = uv ∨ (glue H G h g).ends (swapEdge e) = uv.swap := by
  rcases e with (e | e) | ⟨i, b⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · cases b <;> exact Or.inr rfl

theorem glue_simple {G : LabelledGraph V E} {H : LabelledGraph W E} {g h}
    (hG : G.Simple) (hH : H.Simple) : (glue G H g h).Simple := by
  constructor
  · rintro ((e | e) | ⟨i, b⟩)
    · simpa [glue, leftVertex] using hG.1 e
    · simpa [glue, rightVertex] using hH.1 e
    · cases b <;> simp [glue, leftVertex, rightVertex]
  · rintro ((e | e) | ⟨i, b⟩) ((f | f) | ⟨j, c⟩) he
    · apply congrArg leftLabel
      apply hG.2
      simpa [glue, leftVertex, Prod.swap, Prod.ext_iff] using he
    · simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · cases c <;> simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · apply congrArg rightLabel
      apply hH.2
      simpa [glue, rightVertex, Prod.swap, Prod.ext_iff] using he
    · cases c <;> simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · cases b <;> simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · cases b <;> simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · cases b <;> cases c <;> simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
      · rw [he.2]
      · rw [he.1]

section Connected

variable {G : LabelledGraph V E} {H : LabelledGraph W E} {g : Fin 2 → V} {h : Fin 2 → W}
variable {alive : EarVertex V W → Prop}

private theorem glue_reach_left {u v} (p : Reach (G.On (fun w => alive (leftVertex w))) u v) :
    Reach ((glue G H g h).On alive) (leftVertex u) (leftVertex v) := by
  apply p.map leftVertex
  rintro a b ⟨⟨e, _, h | h⟩, ha, hb⟩
  · exact ⟨⟨leftLabel e, trivial, Or.inl ⟨congrArg leftVertex h.1, congrArg leftVertex h.2⟩⟩,
      ha, hb⟩
  · exact ⟨⟨leftLabel e, trivial, Or.inr ⟨congrArg leftVertex h.1, congrArg leftVertex h.2⟩⟩,
      ha, hb⟩

private theorem glue_reach_right {u v} (p : Reach (H.On (fun w => alive (rightVertex w))) u v) :
    Reach ((glue G H g h).On alive) (rightVertex u) (rightVertex v) := by
  apply p.map rightVertex
  rintro a b ⟨⟨e, _, h | h⟩, ha, hb⟩
  · exact ⟨⟨rightLabel e, trivial, Or.inl ⟨congrArg rightVertex h.1, congrArg rightVertex h.2⟩⟩,
      ha, hb⟩
  · exact ⟨⟨rightLabel e, trivial, Or.inr ⟨congrArg rightVertex h.1, congrArg rightVertex h.2⟩⟩,
      ha, hb⟩

private theorem connected_glue_of_ear
    (hG : G.ConnectedOn (fun v => alive (leftVertex v)))
    (hH : H.ConnectedOn (fun v => alive (rightVertex v)))
    (i : Fin 2) (hli : alive (leftVertex (g i))) (hmi : alive (.inr i))
    (hri : alive (rightVertex (h i)))
    (hm : ∀ j, alive (.inr j) → alive (leftVertex (g j)) ∨ alive (rightVertex (h j))) :
    (glue G H g h).ConnectedOn alive := by
  have midLeft (j : Fin 2) (hj : alive (.inr j)) (hlj : alive (leftVertex (g j))) :
      Reach ((glue G H g h).On alive) (.inr j) (leftVertex (g j)) :=
    ((glue G H g h).on_edge (earLabel j false) hlj hj).reverse on_symm
  have midRight (j : Fin 2) (hj : alive (.inr j)) (hrj : alive (rightVertex (h j))) :
      Reach ((glue G H g h).On alive) (.inr j) (rightVertex (h j)) :=
    (glue G H g h).on_edge (earLabel j true) hj hrj
  apply connectedOn_of_hub (.inr i)
  rintro ((v | w) | j) hv
  · exact (glue_reach_left (hG v (g i) hv hli)).trans ((midLeft i hmi hli).reverse on_symm)
  · exact (glue_reach_right (hH w (h i) hv hri)).trans ((midRight i hmi hri).reverse on_symm)
  · rcases hm j hv with hl | hr
    · exact (midLeft j hv hl).trans ((glue_reach_left (hG _ _ hl hli)).trans
        ((midLeft i hmi hli).reverse on_symm))
    · exact (midRight j hv hr).trans ((glue_reach_right (hH _ _ hr hri)).trans
        ((midRight i hmi hri).reverse on_symm))

private theorem connectedOn_congr {K : LabelledGraph V E} {p q : V → Prop}
    (h : K.ConnectedOn p) (he : ∀ x, p x ↔ q x) : K.ConnectedOn q := by
  intro u v hu hv
  apply (h u v ((he u).mpr hu) ((he v).mpr hv)).map id
  intro a b hab
  exact ⟨hab.1, (he a).mp hab.2.1, (he b).mp hab.2.2⟩

theorem glue_twoConnected (hG : G.TwoConnected) (hH : H.TwoConnected)
    (hg : g 0 ≠ g 1) (hh : h 0 ≠ h 1) : (glue G H g h).TwoConnected := by
  refine ⟨⟨leftVertex (g 0), rightVertex (h 0), .inr 0, by simp [leftVertex, rightVertex],
    by simp [leftVertex], by simp [rightVertex]⟩, ?_, ?_⟩
  · exact connected_glue_of_ear hG.2.1 hH.2.1 0 trivial trivial trivial (fun _ _ => Or.inl trivial)
  rintro ((v | w) | j)
  · have hleft : G.ConnectedOn (fun x => leftVertex x ≠ (leftVertex v : EarVertex V W)) :=
      connectedOn_congr (hG.2.2 v) (by simp [leftVertex])
    have hright : H.ConnectedOn (fun x => rightVertex x ≠ (leftVertex v : EarVertex V W)) :=
      connectedOn_congr hH.2.1 (by simp [leftVertex, rightVertex])
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ v := by
      by_cases hx : g 0 = v
      · exact ⟨1, fun hn => hg (hx.trans hn.symm)⟩
      · exact ⟨0, hx⟩
    exact connected_glue_of_ear hleft hright i (by simpa [leftVertex] using hi)
      (by simp) (by simp [rightVertex]) (fun _ _ => Or.inr (by simp [rightVertex]))
  · have hleft : G.ConnectedOn (fun x => leftVertex x ≠ (rightVertex w : EarVertex V W)) :=
      connectedOn_congr hG.2.1 (by simp [leftVertex, rightVertex])
    have hright : H.ConnectedOn (fun x => rightVertex x ≠ (rightVertex w : EarVertex V W)) :=
      connectedOn_congr (hH.2.2 w) (by simp [rightVertex])
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ w := by
      by_cases hx : h 0 = w
      · exact ⟨1, fun hn => hh (hx.trans hn.symm)⟩
      · exact ⟨0, hx⟩
    exact connected_glue_of_ear hleft hright i (by simp [leftVertex])
      (by simp) (by simpa [rightVertex] using hi) (fun _ _ => Or.inl (by simp [leftVertex]))
  · have hleft : G.ConnectedOn (fun x => leftVertex x ≠ (Sum.inr j : EarVertex V W)) :=
      connectedOn_congr hG.2.1 (by simp [leftVertex])
    have hright : H.ConnectedOn (fun x => rightVertex x ≠ (Sum.inr j : EarVertex V W)) :=
      connectedOn_congr hH.2.1 (by simp [rightVertex])
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ j := by
      by_cases hx : (0 : Fin 2) = j
      · exact ⟨1, by simp [← hx]⟩
      · exact ⟨0, hx⟩
    exact connected_glue_of_ear hleft hright i (by simp [leftVertex])
      (by simpa using hi) (by simp [rightVertex]) (fun _ _ => Or.inl (by simp [leftVertex]))

end Connected

section Forests

variable {G : LabelledGraph V E} {H : LabelledGraph W E} {g : Fin 2 → V} {h : Fin 2 → W}

private noncomputable def middleCut (s : EarLabel E → Prop) (g : Fin 2 → V) (h : Fin 2 → W)
    (p : V → Prop) (q : W → Prop) (empty : Prop) (i : Fin 2) : Prop := by
  classical
  exact if s (earLabel i false) then p (g i) else if s (earLabel i true) then q (h i) else empty

private def glueCut (s : EarLabel E → Prop) (g : Fin 2 → V) (h : Fin 2 → W)
    (p : V → Prop) (q : W → Prop) (empty : Prop) : EarVertex V W → Prop
  | .inl (.inl v) => p v
  | .inl (.inr w) => q w
  | .inr i => middleCut s g h p q empty i

private theorem glueCut_stable {s : EarLabel E → Prop} {p : V → Prop} {q : W → Prop}
    {empty : Prop}
    (hp : ∀ e, s (leftLabel e) → (p (G.ends e).1 ↔ p (G.ends e).2))
    (hq : ∀ e, s (rightLabel e) → (q (H.ends e).1 ↔ q (H.ends e).2))
    (hmatch : ∀ i, s (earLabel i false) → s (earLabel i true) → (p (g i) ↔ q (h i))) :
    ∀ e, s e → (glueCut s g h p q empty ((glue G H g h).ends e).1 ↔
                glueCut s g h p q empty ((glue G H g h).ends e).2) := by
  classical
  rintro ((e | e) | ⟨i, b⟩) he
  · exact hp e he
  · exact hq e he
  · cases b
    · change p (g i) ↔ middleCut s g h p q empty i
      change s (earLabel i false) at he
      simp [middleCut, he]
    · change middleCut s g h p q empty i ↔ q (h i)
      change s (earLabel i true) at he
      by_cases hl : s (earLabel i false)
      · simpa [middleCut, hl] using hmatch i hl he
      · simp [middleCut, hl, he]

private theorem two_ears_at_most_one {s : EarLabel E → Prop}
    (hm : ∃ i b, ¬ s (earLabel i b)) {i j : Fin 2} (hi₀ : s (earLabel i false))
    (hi₁ : s (earLabel i true)) (hj₀ : s (earLabel j false)) (hj₁ : s (earLabel j true)) : i = j := by
  by_cases hn : i = j
  · exact hn
  exfalso
  obtain ⟨l, b, hm⟩ := hm
  have he : l = i ∨ l = j := by
    have hv : i.val ≠ j.val := fun h => hn (Fin.ext h)
    by_cases hli : l.val = i.val
    · exact Or.inl (Fin.ext hli)
    · exact Or.inr (Fin.ext (by omega))
  rcases he with rfl | rfl <;> cases b <;> contradiction

theorem glue_forest {s : EarLabel E → Prop} (hG : G.Forest (fun e => s (leftLabel e)))
    (hH : H.Forest (fun e => s (rightLabel e))) (hm : ∃ i b, ¬ s (earLabel i b)) :
    (glue G H g h).Forest s := by
  classical
  apply forest_iff_cuts.mpr
  intro e he
  let keep := fun f => s f ∧ f ≠ e
  have liftLeft (x : E) (hx : e = leftLabel x) :
      ∃ cut : EarVertex V W → Prop, cut ((glue G H g h).ends e).1 ∧
        ¬ cut ((glue G H g h).ends e).2 ∧ ∀ f, s f → f ≠ e →
          (cut ((glue G H g h).ends f).1 ↔ cut ((glue G H g h).ends f).2) := by
    have hxe : s (leftLabel x) := hx ▸ he
    obtain ⟨p, hl, hr, hp⟩ := forest_iff_cuts.mp hG x hxe
    let q : W → Prop := fun _ => ∃ i, s (earLabel i false) ∧ s (earLabel i true) ∧ p (g i)
    refine ⟨glueCut keep g h p q False, ?_, ?_, ?_⟩
    · rw [hx]; exact hl
    · rw [hx]; exact hr
    · have hhkeep : ∀ j, keep (earLabel j false) → keep (earLabel j true) → (p (g j) ↔ q (h j)) := by
        intro j h0 h1
        refine ⟨fun hj => ⟨j, h0.1, h1.1, hj⟩, ?_⟩
        rintro ⟨i, hi₀, hi₁, hi⟩
        rwa [two_ears_at_most_one hm hi₀ hi₁ h0.1 h1.1] at hi
      exact fun f hf hne => glueCut_stable
        (fun j hj => hp j hj.1 (fun h => hj.2 (h ▸ hx.symm))) (fun _ _ => Iff.rfl) hhkeep f ⟨hf, hne⟩
  have liftRight (x : E) (hx : e = rightLabel x) :
      ∃ cut : EarVertex V W → Prop, cut ((glue G H g h).ends e).1 ∧
        ¬ cut ((glue G H g h).ends e).2 ∧ ∀ f, s f → f ≠ e →
          (cut ((glue G H g h).ends f).1 ↔ cut ((glue G H g h).ends f).2) := by
    have hxe : s (rightLabel x) := hx ▸ he
    obtain ⟨q, hl, hr, hq⟩ := forest_iff_cuts.mp hH x hxe
    let p : V → Prop := fun _ => ∃ i, s (earLabel i false) ∧ s (earLabel i true) ∧ q (h i)
    refine ⟨glueCut keep g h p q False, ?_, ?_, ?_⟩
    · rw [hx]; exact hl
    · rw [hx]; exact hr
    · have hhkeep : ∀ j, keep (earLabel j false) → keep (earLabel j true) → (p (g j) ↔ q (h j)) := by
        intro j h0 h1
        refine ⟨?_, fun hj => ⟨j, h0.1, h1.1, hj⟩⟩
        rintro ⟨i, hi₀, hi₁, hi⟩
        rwa [two_ears_at_most_one hm hi₀ hi₁ h0.1 h1.1] at hi
      exact fun f hf hne => glueCut_stable (fun _ _ => Iff.rfl)
        (fun j hj => hq j hj.1 (fun h => hj.2 (h ▸ hx.symm))) hhkeep f ⟨hf, hne⟩
  rcases e with ((x | x) | ⟨i, b⟩)
  · exact liftLeft x rfl
  · exact liftRight x rfl
  · cases b
    · let q : W → Prop := fun _ => ¬ s (earLabel i true)
      have hremoved : ¬ keep (earLabel i false) := fun h => h.2 rfl
      refine ⟨glueCut keep g h (fun _ => True) q False, trivial, ?_, ?_⟩
      · change ¬ middleCut keep g h (fun _ => True) q False i
        by_cases hp : keep (earLabel i true)
        · simp [middleCut, hremoved, hp, q, hp.1]
        · simp [middleCut, hremoved, hp]
      · have hall : ∀ j, keep (earLabel j false) → keep (earLabel j true) →
            (True ↔ q (h j)) := by
          intro j hj₀ hj₁
          refine ⟨fun _ hi₁ => hremoved ?_, fun _ => trivial⟩
          have hij := two_ears_at_most_one hm he hi₁ hj₀.1 hj₁.1
          simpa only [← hij] using hj₀
        exact fun f hf hne => glueCut_stable (fun _ _ => Iff.rfl)
          (fun _ _ => Iff.rfl) hall f ⟨hf, hne⟩
    · let p : V → Prop := fun _ => s (earLabel i false)
      have hremoved : ¬ keep (earLabel i true) := fun h => h.2 rfl
      refine ⟨glueCut keep g h p (fun _ => False) True, ?_, by intro hf; exact hf, ?_⟩
      · change middleCut keep g h p (fun _ => False) True i
        by_cases hp : keep (earLabel i false)
        · simp [middleCut, hp, p, hp.1]
        · simp [middleCut, hp, hremoved]
      · have hall : ∀ j, keep (earLabel j false) → keep (earLabel j true) →
            (p (g j) ↔ False) := by
          intro j hj₀ hj₁
          refine ⟨fun hi₀ => hremoved ?_, False.elim⟩
          have hij := two_ears_at_most_one hm hi₀ he hj₀.1 hj₁.1
          simpa only [← hij] using hj₁
        exact fun f hf hne => glueCut_stable (fun _ _ => Iff.rfl)
          (fun _ _ => Iff.rfl) hall f ⟨hf, hne⟩

theorem glue_forest_left {s : EarLabel E → Prop} (hf : (glue G H g h).Forest s) :
    G.Forest (fun e => s (leftLabel e)) :=
  forest_of_map leftVertex leftLabel (fun _ _ _ _ h => Sum.inl.inj (Sum.inl.inj h))
    (fun _ => rfl) (fun _ hx => hx) hf

theorem glue_forest_right {s : EarLabel E → Prop} (hf : (glue G H g h).Forest s) :
    H.Forest (fun e => s (rightLabel e)) :=
  forest_of_map rightVertex rightLabel (fun _ _ _ _ h => Sum.inr.inj (Sum.inl.inj h))
    (fun _ => rfl) (fun _ hx => hx) hf

private def earColour (hn : 2 ≤ n) (left right : E → Fin n) : EarLabel E → Fin n
  | .inl (.inl e) => left e
  | .inl (.inr e) => right e
  | .inr (_, false) => ⟨0, by omega⟩
  | .inr (_, true) => ⟨1, by omega⟩

private theorem earColour_omits (hn : 2 ≤ n) (left right : E → Fin n) (c : Fin n) :
    ∃ i b, ¬ earColour hn left right (earLabel i b) = c := by
  by_cases hzero : c.val = 0
  · exact ⟨0, true, fun h => by have hv := congrArg Fin.val h; change 1 = c.val at hv; omega⟩
  · exact ⟨0, false, fun h => hzero (congrArg Fin.val h).symm⟩

theorem glue_colouring_iff {n : Nat} (hn : 2 ≤ n) :
    (glue G H g h).Colouring (glue H G h g) n ↔ G.Colouring H n := by
  constructor
  · rintro ⟨col, hc⟩
    exact ⟨fun e => col (leftLabel e), fun i => ⟨glue_forest_left (hc i).1,
      glue_forest_left (hc i).2⟩⟩
  · rintro ⟨col, hc⟩
    refine ⟨earColour hn col col, fun c => ?_⟩
    exact ⟨glue_forest (hc c).1 (hc c).2 (earColour_omits hn col col c),
      glue_forest (hc c).2 (hc c).1 (earColour_omits hn col col c)⟩

theorem glue_exactColouring {n : Nat} (hn : 2 ≤ n) (hc : G.ExactColouring H n) :
    (glue G H g h).ExactColouring (glue H G h g) n := by
  refine ⟨glue_colouring_iff hn |>.mpr hc.1, ?_⟩
  rintro m ⟨col, hcol⟩
  exact hc.2 m ⟨fun e => col (leftLabel e), fun i => ⟨glue_forest_left (hcol i).1,
    glue_forest_left (hcol i).2⟩⟩

theorem glue_individual_colouring {n : Nat} (hn : 2 ≤ n)
    (hG : G.Colouring G n) (hH : H.Colouring H n) : (glue G H g h).Colouring (glue G H g h) n := by
  obtain ⟨left, hl⟩ := hG
  obtain ⟨right, hr⟩ := hH
  refine ⟨earColour hn left right, fun c => ?_⟩
  have hf := glue_forest (g := g) (h := h) (s := fun e => earColour hn left right e = c)
    (hl c).1 (hr c).1 (earColour_omits hn left right c)
  exact ⟨hf, hf⟩

theorem glue_individual_exact {n : Nat} (hn : 2 ≤ n)
    (hG : G.ExactColouring G n) (hH : H.Colouring H n) :
    (glue G H g h).ExactColouring (glue G H g h) n := by
  refine ⟨glue_individual_colouring hn hG.1 hH, ?_⟩
  rintro m ⟨col, hcol⟩
  exact hG.2 m ⟨fun e => col (leftLabel e), fun i =>
    ⟨glue_forest_left (hcol i).1, glue_forest_left (hcol i).2⟩⟩

end Forests

end Journal.Forests
