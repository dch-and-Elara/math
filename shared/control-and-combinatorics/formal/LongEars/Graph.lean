import LongEars.Basic
import Forests.Assembly

namespace Journal.LongEars

open Journal.Forests Journal.Forests.LabelledGraph

variable {V W E : Type} {L : Nat} {hl : 1 ≤ L}
  {G : LabelledGraph V E} {H : LabelledGraph W E} {g : Fin 2 → V} {h : Fin 2 → W}

private theorem ear_cases (hl : 1 ≤ L) (j : Fin (2 * L)) :
    (Sum.inr j : EarLabel E L) = shortLabel L hl ∨
      ∃ k : Fin (2 * L - 1), (Sum.inr j : EarLabel E L) = longLabel k := by
  by_cases hj : j.val = 0
  · exact Or.inl (congrArg Sum.inr (Fin.ext hj))
  · exact Or.inr ⟨⟨j.val - 1, by omega⟩, congrArg Sum.inr (Fin.ext (by
      change j.val = j.val - 1 + 1
      omega))⟩

@[simp] theorem card_earLabel [Fintype E] :
    Fintype.card (EarLabel E L) = 2 * Fintype.card E + 2 * L := by
  simp [EarLabel, two_mul]

private def pathIndex (L : Nat) : EarVertex V W L → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 2 * L - 1
  | .inr i => i.val + 1

private theorem path_zero (g : Fin 2 → V) (h : Fin 2 → W) :
    pathVertex g h L 0 = leftVertex (g 1) := by simp [pathVertex]

private theorem path_last (hl : 1 ≤ L) (g : Fin 2 → V) (h : Fin 2 → W) :
    pathVertex g h L (2 * L - 1) = rightVertex (h 1) := by
  unfold pathVertex
  rw [dite_eq_right (by omega), dite_eq_right (Nat.lt_irrefl _)]

private theorem path_middle (g : Fin 2 → V) (h : Fin 2 → W) (i : Fin (2 * L - 2)) :
    pathVertex g h L (i.val + 1) = .inr i := by
  unfold pathVertex
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1

private theorem index_path (hl : 1 ≤ L) {j : Nat} (hj : j ≤ 2 * L - 1) :
    pathIndex L (pathVertex g h L j) = j := by
  by_cases hzero : j = 0
  · subst j
    rw [path_zero]
    rfl
  by_cases hlast : j = 2 * L - 1
  · subst j
    rw [path_last hl]
    rfl
  let i : Fin (2 * L - 2) := ⟨j - 1, by omega⟩
  have hi : j = i.val + 1 := by dsimp [i]; omega
  rw [hi, path_middle]
  rfl

private theorem ear_index_strict (j : Fin (2 * L)) :
    pathIndex L ((glue G H g h L hl).ends (.inr j)).1 <
      pathIndex L ((glue G H g h L hl).ends (.inr j)).2 := by
  rcases ear_cases (E := E) hl j with hj | ⟨k, hj⟩
  · rw [hj, glue_ends_short]
    change 0 < 2 * L - 1
    omega
  · rw [hj, glue_ends_long]
    simp only [index_path hl (g := g) (h := h) (show k.val ≤ 2 * L - 1 by omega),
      index_path hl (g := g) (h := h) (show k.val + 1 ≤ 2 * L - 1 by omega)]
    omega

private theorem old_ear_ne {p : EarVertex V W L × EarVertex V W L} {j : Fin (2 * L)}
    (he : p = (glue G H g h L hl).ends (.inr j) ∨
      p = ((glue G H g h L hl).ends (.inr j)).swap)
    (hab : pathIndex L p.1 = pathIndex L p.2) : False := by
  have hh := Nat.ne_of_lt (ear_index_strict (G := G) (H := H) (g := g) (h := h) (hl := hl) j)
  rcases he with he | he
  · exact hh (he ▸ hab)
  · rw [he] at hab
    exact hh hab.symm

private theorem match_symm {A : Type} {p q : A × A}
    (he : p = q ∨ p = q.swap) : q = p ∨ q = p.swap :=
  he.elim (Or.inl ∘ Eq.symm) (fun hv => Or.inr (by rw [hv]; rfl))

private theorem ears_match (hg : g 0 ≠ g 1) {j k : Fin (2 * L)}
    (he : (glue G H g h L hl).ends (.inr j) = (glue G H g h L hl).ends (.inr k) ∨
      (glue G H g h L hl).ends (.inr j) = ((glue G H g h L hl).ends (.inr k)).swap) :
    j = k := by
  let B := glue G H g h L hl
  rcases he with he | he
  · suffices (Sum.inr j : EarLabel E L) = .inr k from Sum.inr.inj this
    have hidx := congrArg (fun p : EarVertex V W L × EarVertex V W L => pathIndex L p.1) he
    rcases ear_cases (E := E) hl j with hje | ⟨j', hje⟩ <;>
      rcases ear_cases (E := E) hl k with hke | ⟨k', hke⟩
    · exact hje.trans hke.symm
    · rw [hje, hke, glue_ends_short, glue_ends_long] at hidx he
      change 0 = pathIndex L (pathVertex g h L k'.val) at hidx
      rw [index_path hl (Nat.le_of_lt k'.isLt)] at hidx
      have hv := congrArg Prod.fst he
      change leftVertex (g 0) = pathVertex g h L k'.val at hv
      rw [← hidx, path_zero] at hv
      exact (hg (Sum.inl.inj (Sum.inl.inj hv))).elim
    · rw [hje, hke, glue_ends_long, glue_ends_short] at hidx he
      change pathIndex L (pathVertex g h L j'.val) = 0 at hidx
      rw [index_path hl (Nat.le_of_lt j'.isLt)] at hidx
      have hv := congrArg Prod.fst he.symm
      change leftVertex (g 0) = pathVertex g h L j'.val at hv
      rw [hidx, path_zero] at hv
      exact (hg (Sum.inl.inj (Sum.inl.inj hv))).elim
    · rw [hje, hke, glue_ends_long, glue_ends_long] at hidx
      change pathIndex L (pathVertex g h L j'.val) = pathIndex L (pathVertex g h L k'.val) at hidx
      rw [index_path hl (Nat.le_of_lt j'.isLt), index_path hl (Nat.le_of_lt k'.isLt)] at hidx
      exact hje.trans ((congrArg longLabel (Fin.ext hidx)).trans hke.symm)
  · have hj := ear_index_strict (G := G) (H := H) (g := g) (h := h) (hl := hl) j
    have hk := ear_index_strict (G := G) (H := H) (g := g) (h := h) (hl := hl) k
    have ha : pathIndex L (B.ends (.inr j)).1 = pathIndex L (B.ends (.inr k)).2 :=
      congrArg (fun p => pathIndex L p.1) he
    have hb : pathIndex L (B.ends (.inr j)).2 = pathIndex L (B.ends (.inr k)).1 :=
      congrArg (fun p => pathIndex L p.2) he
    exact (Nat.lt_asymm hj (hb.trans_lt (hk.trans_eq ha.symm))).elim

theorem glue_simple (hG : G.Simple) (hH : H.Simple) (hg : g 0 ≠ g 1)
    (_hh : h 0 ≠ h 1) : (glue G H g h L hl).Simple := by
  constructor
  · rintro ((e | e) | j)
    · simpa [glue, leftVertex] using hG.1 e
    · simpa [glue, rightVertex] using hH.1 e
    · intro he
      exact (Nat.ne_of_lt (ear_index_strict j)) (congrArg _ he)
  · rintro ((e | e) | j) ((f | f) | k) he
    · exact congrArg leftLabel (hG.2 e f (by
        simpa [glue, leftVertex, Prod.swap, Prod.ext_iff] using he))
    · simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · exact (old_ear_ne (G := G) (H := H) (hl := hl) he rfl).elim
    · simp [glue, leftVertex, rightVertex, Prod.swap, Prod.ext_iff] at he
    · exact congrArg rightLabel (hH.2 e f (by
        simpa [glue, rightVertex, Prod.swap, Prod.ext_iff] using he))
    · exact (old_ear_ne (G := G) (H := H) (hl := hl) he rfl).elim
    · exact (old_ear_ne (G := G) (H := H) (hl := hl) (match_symm he) rfl).elim
    · exact (old_ear_ne (G := G) (H := H) (hl := hl) (match_symm he) rfl).elim
    · exact congrArg Sum.inr (ears_match (hl := hl) hg he)

theorem glue_forest_left {s : EarLabel E L → Prop}
    (hf : (glue G H g h L hl).Forest s) : G.Forest (fun e => s (.inl (.inl e))) :=
  forest_of_map leftVertex leftLabel (fun _ _ _ _ he => Sum.inl.inj (Sum.inl.inj he))
    (fun _ => rfl) (fun _ hx => hx) hf

theorem glue_forest_right {s : EarLabel E L → Prop}
    (hf : (glue G H g h L hl).Forest s) : H.Forest (fun e => s (.inl (.inr e))) :=
  forest_of_map rightVertex rightLabel (fun _ _ _ _ he => Sum.inr.inj (Sum.inl.inj he))
    (fun _ => rfl) (fun _ hx => hx) hf

section Forest

private def glueCut (p : V → Prop) (q : W → Prop) (f : Nat → Prop) :
    EarVertex V W L → Prop
  | .inl (.inl v) => p v
  | .inl (.inr w) => q w
  | .inr j => f (j.val + 1)

private theorem glueCut_path (hl : 1 ≤ L) {p : V → Prop} {q : W → Prop} {f : Nat → Prop}
    (hp : p (g 1) ↔ f 0) (hq : q (h 1) ↔ f (2 * L - 1))
    {j : Nat} (hj : j ≤ 2 * L - 1) :
    glueCut p q f (pathVertex g h L j) ↔ f j := by
  by_cases hzero : j = 0
  · rw [hzero, path_zero]; exact hp
  by_cases hlast : j = 2 * L - 1
  · rw [hlast, path_last hl]; exact hq
  let i : Fin (2 * L - 2) := ⟨j - 1, by omega⟩
  have hi : j = i.val + 1 := by dsimp [i]; omega
  rw [hi, path_middle]
  rfl

private theorem cut_stable {t : EarLabel E L → Prop}
    {p : V → Prop} {q : W → Prop} {f : Nat → Prop}
    (hp : ∀ e, t (leftLabel e) → (p (G.ends e).1 ↔ p (G.ends e).2))
    (hq : ∀ e, t (rightLabel e) → (q (H.ends e).1 ↔ q (H.ends e).2))
    (hs : t (shortLabel L hl) → (p (g 0) ↔ q (h 0)))
    (hlp : p (g 1) ↔ f 0) (hlq : q (h 1) ↔ f (2 * L - 1))
    (hf : ∀ j : Fin (2 * L - 1), t (longLabel j) → (f j.val ↔ f (j.val + 1))) :
    ∀ e, t e → (glueCut p q f ((glue G H g h L hl).ends e).1 ↔
      glueCut p q f ((glue G H g h L hl).ends e).2) := by
  rintro ((e | e) | j) he
  · exact hp e he
  · exact hq e he
  · rcases ear_cases (E := E) hl j with hje | ⟨k, hje⟩
    · rw [hje] at he ⊢
      exact hs he
    · rw [hje] at he ⊢
      rw [glue_ends_long, glueCut_path (hl := hl) hlp hlq (j := k.val) (by omega),
        glueCut_path (hl := hl) hlp hlq (j := k.val + 1) (by omega)]
      exact hf k he

private theorem ear_omission {s : EarLabel E L → Prop}
    (ho : ∃ j, ¬ s (.inr j)) :
    ¬ s (shortLabel L hl) ∨ ∃ j : Fin (2 * L - 1), ¬ s (longLabel j) := by
  obtain ⟨j, hj⟩ := ho
  rcases ear_cases (E := E) hl j with he | ⟨k, he⟩
  · exact Or.inl (he ▸ hj)
  · exact Or.inr ⟨k, he ▸ hj⟩

/-- Assign the path the two terminal values, with a possible change across one edge. -/
private theorem extend_cut {t : EarLabel E L → Prop}
    {p : V → Prop} {q : W → Prop}
    (hp : ∀ e, t (leftLabel e) → (p (G.ends e).1 ↔ p (G.ends e).2))
    (hq : ∀ e, t (rightLabel e) → (q (H.ends e).1 ↔ q (H.ends e).2))
    (hs : t (shortLabel L hl) → (p (g 0) ↔ q (h 0)))
    (m : Fin (2 * L - 1)) (hm : t (longLabel m) → (p (g 1) ↔ q (h 1))) :
    ∃ f : Nat → Prop, ∀ e, t e → (glueCut p q f ((glue G H g h L hl).ends e).1 ↔
      glueCut p q f ((glue G H g h L hl).ends e).2) := by
  let f := fun k : Nat => if k ≤ m.val then p (g 1) else q (h 1)
  refine ⟨f, cut_stable hp hq hs (by simp [f]) (by simp [f, Nat.not_le.mpr m.isLt]) ?_⟩
  intro j hj
  by_cases he : j = m
  · subst j
    simpa [f, Nat.not_succ_le_self] using hm hj
  have hv : j.val ≠ m.val := fun hh => he (Fin.ext hh)
  by_cases hj' : j.val ≤ m.val
  · simp [f, hj', show j.val + 1 ≤ m.val by omega]
  · simp [f, hj', show ¬ j.val + 1 ≤ m.val by omega]

private theorem left_cut {s : EarLabel E L → Prop} {x : E}
    (hG : G.Forest (fun e => s (leftLabel e))) (hx : s (leftLabel x))
    (ho : ∃ j, ¬ s (.inr j)) :
    ∃ c : EarVertex V W L → Prop, c ((glue G H g h L hl).ends (leftLabel x)).1 ∧
      ¬ c ((glue G H g h L hl).ends (leftLabel x)).2 ∧
      ∀ f, s f → f ≠ leftLabel x →
        (c ((glue G H g h L hl).ends f).1 ↔ c ((glue G H g h L hl).ends f).2) := by
  obtain ⟨p, hp₁, hp₂, hp⟩ := forest_iff_cuts.mp hG x hx
  let t := fun f => s f ∧ f ≠ leftLabel x
  have hp' : ∀ e, t (leftLabel e) → (p (G.ends e).1 ↔ p (G.ends e).2) :=
    fun e he => hp e he.1 (fun heq => he.2 (congrArg leftLabel heq))
  rcases ear_omission (hl := hl) ho with hs | ⟨m, hm⟩
  · let q : W → Prop := fun _ => p (g 1)
    obtain ⟨f, hf⟩ := extend_cut (G := G) (H := H) (g := g) (h := h) (hl := hl)
      (q := q) hp' (fun _ _ => Iff.rfl) (fun ht => (hs ht.1).elim)
      ⟨0, by omega⟩ (fun _ => Iff.rfl)
    exact ⟨glueCut p q f, hp₁, hp₂, fun e he hn => hf e ⟨he, hn⟩⟩
  · let q : W → Prop := fun _ => p (g 0)
    obtain ⟨f, hf⟩ := extend_cut (G := G) (H := H) (g := g) (h := h) (hl := hl)
      (q := q) hp' (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) m (fun ht => (hm ht.1).elim)
    exact ⟨glueCut p q f, hp₁, hp₂, fun e he hn => hf e ⟨he, hn⟩⟩

private theorem right_cut {s : EarLabel E L → Prop} {x : E}
    (hH : H.Forest (fun e => s (rightLabel e))) (hx : s (rightLabel x))
    (ho : ∃ j, ¬ s (.inr j)) :
    ∃ c : EarVertex V W L → Prop, c ((glue G H g h L hl).ends (rightLabel x)).1 ∧
      ¬ c ((glue G H g h L hl).ends (rightLabel x)).2 ∧
      ∀ f, s f → f ≠ rightLabel x →
        (c ((glue G H g h L hl).ends f).1 ↔ c ((glue G H g h L hl).ends f).2) := by
  obtain ⟨q, hq₁, hq₂, hq⟩ := forest_iff_cuts.mp hH x hx
  let t := fun f => s f ∧ f ≠ rightLabel x
  have hq' : ∀ e, t (rightLabel e) → (q (H.ends e).1 ↔ q (H.ends e).2) :=
    fun e he => hq e he.1 (fun heq => he.2 (congrArg rightLabel heq))
  rcases ear_omission (hl := hl) ho with hs | ⟨m, hm⟩
  · let p : V → Prop := fun _ => q (h 1)
    obtain ⟨f, hf⟩ := extend_cut (G := G) (H := H) (g := g) (h := h) (hl := hl)
      (p := p) (fun _ _ => Iff.rfl) hq' (fun ht => (hs ht.1).elim)
      ⟨0, by omega⟩ (fun _ => Iff.rfl)
    exact ⟨glueCut p q f, hq₁, hq₂, fun e he hn => hf e ⟨he, hn⟩⟩
  · let p : V → Prop := fun _ => q (h 0)
    obtain ⟨f, hf⟩ := extend_cut (G := G) (H := H) (g := g) (h := h) (hl := hl)
      (p := p) (fun _ _ => Iff.rfl) hq' (fun _ => Iff.rfl) m (fun ht => (hm ht.1).elim)
    exact ⟨glueCut p q f, hq₁, hq₂, fun e he hn => hf e ⟨he, hn⟩⟩

/-- A proper subset of the added labels extends the two old forests. -/
theorem glue_forest {s : EarLabel E L → Prop}
    (hG : G.Forest (fun e => s (.inl (.inl e))))
    (hH : H.Forest (fun e => s (.inl (.inr e))))
    (ho : ∃ j, ¬ s (.inr j)) : (glue G H g h L hl).Forest s := by
  apply forest_iff_cuts.mpr
  rintro ((x | x) | j) he
  · exact left_cut hG he ho
  · exact right_cut hH he ho
  rcases ear_cases (E := E) hl j with hje | ⟨k, hje⟩
  · rw [hje] at he ⊢
    have hout : ∃ m : Fin (2 * L - 1), ¬ s (longLabel m) :=
      (ear_omission (hl := hl) ho).resolve_left (fun hn => hn he)
    obtain ⟨m, hm⟩ := hout
    let t := fun f => s f ∧ f ≠ shortLabel L hl
    obtain ⟨f, hf⟩ := extend_cut (G := G) (H := H) (g := g) (h := h) (hl := hl)
      (t := t) (p := fun _ => True) (q := fun _ => False)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun ht => (ht.2 rfl).elim)
      m (fun ht => (hm ht.1).elim)
    exact ⟨glueCut (fun _ => True) (fun _ => False) f, trivial, id, fun e hs hn => hf e ⟨hs, hn⟩⟩
  · rw [hje] at he ⊢
    let t := fun e => s e ∧ e ≠ longLabel k
    rcases ear_omission (hl := hl) ho with hs | ⟨m, hm⟩
    · let f := fun i : Nat => i ≤ k.val
      have hp : True ↔ f 0 := by simp [f]
      have hq : False ↔ f (2 * L - 1) := by simp [f, Nat.not_le.mpr k.isLt]
      refine ⟨glueCut (fun _ => True) (fun _ => False) f, ?_, ?_, ?_⟩
      · rw [glue_ends_long, glueCut_path (hl := hl) hp hq (j := k.val) (by omega)]
      · rw [glue_ends_long, glueCut_path (hl := hl) hp hq (j := k.val + 1) (by omega)]
        exact Nat.not_succ_le_self _
      · have hf : ∀ j : Fin (2 * L - 1), t (longLabel j) → (f j.val ↔ f (j.val + 1)) := by
          intro j hj
          have hne : j.val ≠ k.val := fun h => hj.2 (congrArg longLabel (Fin.ext h))
          dsimp [f]
          omega
        exact fun e hse hne => cut_stable (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
          (fun ht => (hs ht.1).elim) hp hq hf e ⟨hse, hne⟩
    · have hkm : k.val ≠ m.val := fun h => hm ((congrArg longLabel (Fin.ext h)) ▸ he)
      -- Both old components have the same cut value. The segment between the two
      -- omitted edges has the opposite value.
      let f := fun i : Nat => (i ≤ k.val ↔ i ≤ m.val) ↔ k.val ≤ m.val
      have hq : f 0 ↔ f (2 * L - 1) := by
        have hk := k.isLt
        have hm' := m.isLt
        dsimp [f]
        omega
      refine ⟨glueCut (fun _ => f 0) (fun _ => f 0) f, ?_, ?_, ?_⟩
      · rw [glue_ends_long, glueCut_path (hl := hl) Iff.rfl hq (j := k.val) (by omega)]
        dsimp [f]
        omega
      · rw [glue_ends_long, glueCut_path (hl := hl) Iff.rfl hq (j := k.val + 1) (by omega)]
        dsimp [f]
        omega
      · have hf : ∀ j : Fin (2 * L - 1), t (longLabel j) → (f j.val ↔ f (j.val + 1)) := by
          intro j hj
          have hjk : j.val ≠ k.val := fun h => hj.2 (congrArg longLabel (Fin.ext h))
          have hjm : j.val ≠ m.val := fun h => hm ((congrArg longLabel (Fin.ext h)) ▸ hj.1)
          dsimp [f]
          omega
        exact fun e hse hne => cut_stable (G := G) (H := H) (g := g) (h := h) (hl := hl)
          (p := fun _ => f 0) (q := fun _ => f 0) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
          (fun _ => Iff.rfl) Iff.rfl hq hf e ⟨hse, hne⟩

end Forest

section Connected

private theorem reach_embed {A B F : Type} {P : LabelledGraph A F} {Q : LabelledGraph B E}
    {alive : B → Prop} (vmap : A → B) (emap : F → E)
    (hend : ∀ e, Q.ends (emap e) = Prod.map vmap vmap (P.ends e))
    {u v : A} (r : Reach (P.On (fun x => alive (vmap x))) u v) :
    Reach (Q.On alive) (vmap u) (vmap v) := by
  apply r.map vmap
  rintro _ _ ⟨⟨e, _, hh | hh⟩, ha, hb⟩
  · exact ⟨⟨emap e, trivial, Or.inl ⟨by rw [hend]; exact congrArg vmap hh.1,
      by rw [hend]; exact congrArg vmap hh.2⟩⟩, ha, hb⟩
  · exact ⟨⟨emap e, trivial, Or.inr ⟨by rw [hend]; exact congrArg vmap hh.1,
      by rw [hend]; exact congrArg vmap hh.2⟩⟩, ha, hb⟩

private theorem connectedOn_congr {A F : Type} {P : LabelledGraph A F} {p q : A → Prop}
    (hp : P.ConnectedOn p) (he : ∀ x, p x ↔ q x) : P.ConnectedOn q := by
  intro u v hu hv
  apply (hp u v ((he u).mpr hu) ((he v).mpr hv)).map id
  intro a b hab
  exact ⟨hab.1, (he a).mp hab.2.1, (he b).mp hab.2.2⟩

variable {alive : EarVertex V W L → Prop}

private theorem path_reach {a b : Nat} (hab : a ≤ b) (hb : b ≤ 2 * L - 1)
    (ha : ∀ i, a ≤ i → i ≤ b → alive (pathVertex g h L i)) :
    Reach ((glue G H g h L hl).On alive) (pathVertex g h L a) (pathVertex g h L b) := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact .refl
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a
      exact .refl
    · have ha' : a ≤ b := by omega
      have prev := ih ha' (by omega) (fun i hi₁ hi₂ => ha i hi₁ (by omega))
      let j : Fin (2 * L - 1) := ⟨b, by omega⟩
      have step := (glue G H g h L hl).on_edge (alive := alive) (longLabel j)
      rw [glue_ends_long] at step
      exact prev.trans (step (ha b ha' (by omega)) (ha (b + 1) (by omega) (by omega)))

private theorem path_reach_all (ha : ∀ k, k ≤ 2 * L - 1 → alive (pathVertex g h L k)) :
    Reach ((glue G H g h L hl).On alive) (leftVertex (g 1)) (rightVertex (h 1)) := by
  simpa only [path_zero, path_last hl] using
    (path_reach (G := G) (H := H) (hl := hl) (g := g) (h := h)
      (Nat.zero_le (2 * L - 1)) (Nat.le_refl _) (fun i _ hi => ha i hi))

private theorem middle_reaches {a : Nat}
    (ha : ∀ k, k ≤ 2 * L - 1 → k ≠ a → alive (pathVertex g h L k))
    (j : Fin (2 * L - 2)) (hj : j.val + 1 ≠ a) :
    (alive (leftVertex (g 1)) ∧
      Reach ((glue G H g h L hl).On alive) (.inr j) (leftVertex (g 1))) ∨
    (alive (rightVertex (h 1)) ∧
      Reach ((glue G H g h L hl).On alive) (.inr j) (rightVertex (h 1))) := by
  by_cases hj' : j.val + 1 < a
  · have p := path_reach (G := G) (H := H) (hl := hl) (g := g) (h := h)
      (Nat.zero_le (j.val + 1)) (by omega) (fun i _ hi => ha i (by omega) (by omega))
    rw [path_zero, path_middle] at p
    exact Or.inl ⟨by simpa only [path_zero] using ha 0 (by omega) (by omega), p.reverse on_symm⟩
  · have p := path_reach (G := G) (H := H) (hl := hl) (g := g) (h := h)
      (show j.val + 1 ≤ 2 * L - 1 by omega) (Nat.le_refl _)
      (fun i hi _ => ha i (by omega) (by omega))
    rw [path_middle, path_last hl] at p
    exact Or.inr ⟨by simpa only [path_last hl] using ha (2 * L - 1) (by omega) (by omega), p⟩

/-- Each remaining interior vertex reaches a terminal on its side of the deleted index. -/
private theorem middle_reaches_deleted (z : EarVertex V W L) (j : Fin (2 * L - 2))
    (hj : (Sum.inr j : EarVertex V W L) ≠ z) :
    (leftVertex (g 1) ≠ z ∧
      Reach ((glue G H g h L hl).On (· ≠ z)) (.inr j) (leftVertex (g 1))) ∨
    (rightVertex (h 1) ≠ z ∧
      Reach ((glue G H g h L hl).On (· ≠ z)) (.inr j) (rightVertex (h 1))) := by
  refine middle_reaches (G := G) (H := H) (g := g) (h := h) (alive := (· ≠ z))
    (a := pathIndex L z) (hl := hl) ?_ j ?_
  · intro k hk hne he
    exact hne ((index_path hl hk).symm.trans (congrArg (pathIndex L) he))
  · rcases z with ((v | w) | k)
    · change j.val + 1 ≠ 0
      omega
    · change j.val + 1 ≠ 2 * L - 1
      omega
    · change j.val + 1 ≠ k.val + 1
      intro he
      exact hj (congrArg Sum.inr (Fin.ext (by omega)))

private theorem connected_of_bridge
    (hG : G.ConnectedOn (fun v => alive (leftVertex v)))
    (hH : H.ConnectedOn (fun w => alive (rightVertex w)))
    (i : Fin 2) (hli : alive (leftVertex (g i))) (hri : alive (rightVertex (h i)))
    (bridge : Reach ((glue G H g h L hl).On alive) (leftVertex (g i)) (rightVertex (h i)))
    (hm : ∀ j : Fin (2 * L - 2), alive (.inr j) →
      (alive (leftVertex (g 1)) ∧
        Reach ((glue G H g h L hl).On alive) (.inr j) (leftVertex (g 1))) ∨
      (alive (rightVertex (h 1)) ∧
        Reach ((glue G H g h L hl).On alive) (.inr j) (rightVertex (h 1)))) :
    (glue G H g h L hl).ConnectedOn alive := by
  have leftHub (v : V) (hv : alive (leftVertex v)) :
      Reach ((glue G H g h L hl).On alive) (leftVertex v) (leftVertex (g i)) :=
    reach_embed leftVertex leftLabel (fun _ => rfl) (hG v _ hv hli)
  have rightHub (w : W) (hw : alive (rightVertex w)) :
      Reach ((glue G H g h L hl).On alive) (rightVertex w) (leftVertex (g i)) :=
    (reach_embed rightVertex rightLabel (fun _ => rfl) (hH w _ hw hri)).trans (bridge.reverse on_symm)
  apply connectedOn_of_hub (leftVertex (g i))
  rintro ((v | w) | j) hx
  · exact leftHub v hx
  · exact rightHub w hx
  · rcases hm j hx with ⟨ha, hp⟩ | ⟨ha, hp⟩
    · exact hp.trans (leftHub _ ha)
    · exact hp.trans (rightHub _ ha)

private theorem short_bridge (hp : alive (leftVertex (g 0))) (hq : alive (rightVertex (h 0))) :
    Reach ((glue G H g h L hl).On alive) (leftVertex (g 0)) (rightVertex (h 0)) :=
  (glue G H g h L hl).on_edge (shortLabel L hl) hp hq

theorem glue_twoConnected (hG : G.TwoConnected) (hH : H.TwoConnected)
    (hg : g 0 ≠ g 1) (hh : h 0 ≠ h 1) : (glue G H g h L hl).TwoConnected := by
  refine ⟨⟨leftVertex (g 0), leftVertex (g 1), rightVertex (h 0),
    by simpa [leftVertex] using hg, by simp [leftVertex, rightVertex],
    by simp [leftVertex, rightVertex]⟩, ?_, ?_⟩
  · exact connected_of_bridge hG.2.1 hH.2.1 0 trivial trivial (short_bridge trivial trivial)
      (fun j _ => middle_reaches (G := G) (H := H) (g := g) (h := h) (alive := fun _ => True)
        (hl := hl) (a := 2 * L) (fun _ _ _ => trivial) j (by omega))
  rintro ((v | w) | j)
  · let z : EarVertex V W L := leftVertex v
    change (glue G H g h L hl).ConnectedOn (· ≠ z)
    have hleft : G.ConnectedOn (fun x => leftVertex x ≠ z) :=
      connectedOn_congr (hG.2.2 v) (by simp [z, leftVertex])
    have hright : H.ConnectedOn (fun x => rightVertex x ≠ z) :=
      connectedOn_congr hH.2.1 (by simp [z, leftVertex, rightVertex])
    by_cases hv : g 0 = v
    · have ha : ∀ k, k ≤ 2 * L - 1 → pathVertex g h L k ≠ z := by
        intro k hk he
        have hzero : k = 0 := (index_path hl hk).symm.trans (congrArg (pathIndex L) he)
        rw [hzero, path_zero] at he
        exact hg (hv.trans (Sum.inl.inj (Sum.inl.inj he)).symm)
      exact connected_of_bridge hleft hright 1
        (by simpa only [path_zero] using ha 0 (by omega))
        (by simpa only [path_last hl] using ha (2 * L - 1) (by omega))
        (path_reach_all ha) (fun j hj => middle_reaches_deleted z j hj)
    · have hp : leftVertex (g 0) ≠ z := by simpa [z, leftVertex] using hv
      have hq : rightVertex (h 0) ≠ z := by simp [z, leftVertex, rightVertex]
      exact connected_of_bridge hleft hright 0 hp hq (short_bridge hp hq)
        (fun j hj => middle_reaches_deleted z j hj)
  · let z : EarVertex V W L := rightVertex w
    change (glue G H g h L hl).ConnectedOn (· ≠ z)
    have hleft : G.ConnectedOn (fun x => leftVertex x ≠ z) :=
      connectedOn_congr hG.2.1 (by simp [z, leftVertex, rightVertex])
    have hright : H.ConnectedOn (fun x => rightVertex x ≠ z) :=
      connectedOn_congr (hH.2.2 w) (by simp [z, rightVertex])
    by_cases hw : h 0 = w
    · have ha : ∀ k, k ≤ 2 * L - 1 → pathVertex g h L k ≠ z := by
        intro k hk he
        have hlast : k = 2 * L - 1 := (index_path hl hk).symm.trans (congrArg (pathIndex L) he)
        rw [hlast, path_last hl] at he
        exact hh (hw.trans (Sum.inr.inj (Sum.inl.inj he)).symm)
      exact connected_of_bridge hleft hright 1
        (by simpa only [path_zero] using ha 0 (by omega))
        (by simpa only [path_last hl] using ha (2 * L - 1) (by omega))
        (path_reach_all ha) (fun j hj => middle_reaches_deleted z j hj)
    · have hp : leftVertex (g 0) ≠ z := by simp [z, leftVertex, rightVertex]
      have hq : rightVertex (h 0) ≠ z := by simpa [z, rightVertex] using hw
      exact connected_of_bridge hleft hright 0 hp hq (short_bridge hp hq)
        (fun j hj => middle_reaches_deleted z j hj)
  · let z : EarVertex V W L := .inr j
    have hleft : G.ConnectedOn (fun x => leftVertex x ≠ z) :=
      connectedOn_congr hG.2.1 (by simp [z, leftVertex])
    have hright : H.ConnectedOn (fun x => rightVertex x ≠ z) :=
      connectedOn_congr hH.2.1 (by simp [z, rightVertex])
    have hp : leftVertex (g 0) ≠ z := by simp [z, leftVertex]
    have hq : rightVertex (h 0) ≠ z := by simp [z, rightVertex]
    exact connected_of_bridge hleft hright 0 hp hq (short_bridge hp hq)
      (fun j hj => middle_reaches_deleted z j hj)

end Connected

section Isomorphism

def swapVertex : EarVertex V W L → EarVertex W V L
  | .inl (.inl v) => rightVertex v
  | .inl (.inr w) => leftVertex w
  | .inr j => .inr j.rev

@[simp] theorem swapVertex_inv (v : EarVertex V W L) : swapVertex (swapVertex v) = v := by
  rcases v with ((v | w) | j) <;> simp [swapVertex, leftVertex, rightVertex]

private theorem swap_path (hl : 1 ≤ L) {k : Nat} (hk : k ≤ 2 * L - 1) :
    swapVertex (pathVertex g h L k) = pathVertex h g L (2 * L - 1 - k) := by
  by_cases hzero : k = 0
  · subst k
    simp [path_zero, path_last hl, swapVertex, leftVertex]
  by_cases hlast : k = 2 * L - 1
  · subst k
    simp [path_last hl, path_zero, swapVertex, rightVertex]
  let j : Fin (2 * L - 2) := ⟨k - 1, by omega⟩
  let j' : Fin (2 * L - 2) := ⟨2 * L - 1 - k - 1, by omega⟩
  have hj : k = j.val + 1 := by dsimp [j]; omega
  have hj' : 2 * L - 1 - k = j'.val + 1 := by dsimp [j']; omega
  conv_lhs => rw [hj, path_middle]
  rw [hj', path_middle]
  change Sum.inr j.rev = Sum.inr j'
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  dsimp [j, j']
  omega

private theorem swap_adj_forward {u v : EarVertex V W L}
    (hadj : (glue G H g h L hl).Adj (fun _ => True) u v) :
    (glue H G h g L hl).Adj (fun _ => True) (swapVertex u) (swapVertex v) := by
  suffices hemp : ∀ e : EarLabel E L, ∃ e' : EarLabel E L,
      let uv := Prod.map swapVertex swapVertex ((glue G H g h L hl).ends e)
      (glue H G h g L hl).ends e' = uv ∨ (glue H G h g L hl).ends e' = uv.swap by
    obtain ⟨e, _, hends⟩ := hadj
    obtain ⟨e', he'⟩ := hemp e
    refine ⟨e', trivial, ?_⟩
    rcases hends with hh | hh
    · rcases he' with he' | he'
      · exact Or.inl ⟨(congrArg Prod.fst he').trans (congrArg swapVertex hh.1),
          (congrArg Prod.snd he').trans (congrArg swapVertex hh.2)⟩
      · exact Or.inr ⟨(congrArg Prod.fst he').trans (congrArg swapVertex hh.2),
          (congrArg Prod.snd he').trans (congrArg swapVertex hh.1)⟩
    · rcases he' with he' | he'
      · exact Or.inr ⟨(congrArg Prod.fst he').trans (congrArg swapVertex hh.1),
          (congrArg Prod.snd he').trans (congrArg swapVertex hh.2)⟩
      · exact Or.inl ⟨(congrArg Prod.fst he').trans (congrArg swapVertex hh.2),
          (congrArg Prod.snd he').trans (congrArg swapVertex hh.1)⟩
  rintro ((e | e) | j)
  · exact ⟨rightLabel e, Or.inl rfl⟩
  · exact ⟨leftLabel e, Or.inl rfl⟩
  · rcases ear_cases (E := E) hl j with he | ⟨k, he⟩
    · rw [he]
      exact ⟨shortLabel L hl, Or.inr rfl⟩
    · rw [he]
      refine ⟨longLabel k.rev, Or.inr ?_⟩
      simp only [glue_ends_long, Prod.map, Prod.swap, swap_path (hl := hl) (show k.val ≤ 2 * L - 1 by omega),
        swap_path (hl := hl) (show k.val + 1 ≤ 2 * L - 1 by omega), Fin.val_rev]
      congr 2; omega

/-- Exchanging components reverses the long path and the direct edge. -/
theorem glue_underlyingIso :
    UnderlyingIso (glue G H g h L hl) (glue H G h g L hl) := by
  refine ⟨⟨swapVertex, swapVertex, swapVertex_inv, swapVertex_inv⟩,
    fun u v => ⟨swap_adj_forward, ?_⟩⟩
  intro hadj
  change (glue H G h g L hl).Adj (fun _ => True) (swapVertex u) (swapVertex v) at hadj
  simpa only [swapVertex_inv] using (swap_adj_forward (G := H) (H := G) hadj)

end Isomorphism

end Journal.LongEars
