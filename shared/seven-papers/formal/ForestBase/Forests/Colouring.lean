import Forests.Split

namespace Journal.Forests

open LabelledGraph

def localColour (k : Nat) (hk : 2 ≤ k) (e : BlockLabel k) : Fin (k + 1) :=
  if e.2.val = 0 then ⟨(nextLeaf e.1).val, by have := (nextLeaf e.1).isLt; omega⟩
  else if e.2.val = 1 then ⟨e.1.val, by have := e.1.isLt; omega⟩
  else ⟨e.2.val + 1, by have := e.2.isLt; omega⟩

def individualGColour (k : Nat) (hk : 2 ≤ k) (e : BlockLabel k) : Fin k :=
  if e.2.val = 0 then ⟨if e.1.val = 1 then 1 else 0, by split <;> omega⟩
  else if e.2.val = 1 then ⟨if e.1.val = 0 then 0 else 1, by split <;> omega⟩
  else e.2

private def tag (e : BlockLabel k) : BlockLabel 2 :=
  (e.1, if e.2.val = 0 then 0 else 1)

private def vertexBit (v : Option (Fin 3)) : Nat :=
  match v with
  | none => 3
  | some i => i.val

private def cutBit (mask : Fin 16) (v : Option (Fin 3)) : Bool :=
  mask.val.testBit (vertexBit v)

/-- A six-label certificate uses all sixteen vertex cuts of an ordinary K4.
The computation is only for this fixed template; parallel copies are handled separately. -/
private def TemplateCuts (G : LabelledGraph (Option (Fin 3)) (BlockLabel 2))
    (s : Fin 3 → Fin 2 → Bool) : Prop :=
  ∀ i j, s i j = true → ∃ mask : Fin 16,
    cutBit mask (G.ends (i, j)).1 = true ∧ cutBit mask (G.ends (i, j)).2 = false ∧
    ∀ i' j', s i' j' = true → (i' ≠ i ∨ j' ≠ j) →
      cutBit mask (G.ends (i', j')).1 = cutBit mask (G.ends (i', j')).2

private instance (G : LabelledGraph (Option (Fin 3)) (BlockLabel 2))
    (s : Fin 3 → Fin 2 → Bool) : Decidable (TemplateCuts G s) := by
  unfold TemplateCuts
  infer_instance

private theorem forest_of_templateCuts {G} {s} (h : TemplateCuts G s) :
    G.Forest (fun e => s e.1 e.2 = true) := by
  apply forest_iff_cuts.mpr
  rintro ⟨i, j⟩ he
  obtain ⟨mask, hl, hr, hmask⟩ := h i j he
  refine ⟨fun v => cutBit mask v = true, hl, by simp [hr], ?_⟩
  rintro ⟨i', j'⟩ hf hne
  have hij : i' ≠ i ∨ j' ≠ j := by
    by_cases hi : i' = i
    · subst i'
      exact Or.inr (fun hj => hne (by simp [hj]))
    · exact Or.inl hi
  change (cutBit mask (G.ends (i', j')).1 = true) ↔ (cutBit mask (G.ends (i', j')).2 = true)
  rw [hmask i' j' hf hij]

private theorem localG_small : ∀ c : Fin 3, TemplateCuts (blockG 2)
    (fun i j => decide ((localColour 2 (by decide) (i, j)) = c)) := by decide

private theorem localH_small : ∀ c : Fin 3, TemplateCuts (blockH 2)
    (fun i j => decide ((localColour 2 (by decide) (i, j)) = c)) := by decide

private theorem individualG_small : ∀ c : Fin 2, TemplateCuts (blockG 2)
    (fun i j => decide ((individualGColour 2 (by decide) (i, j)) = c)) := by decide

private theorem spokesG : TemplateCuts (blockG 2) (fun _ j => decide (j = 1)) := by decide
private theorem spokesH : TemplateCuts (blockH 2) (fun _ j => decide (j = 1)) := by decide

private theorem blockG_tag (e : BlockLabel k) :
    (blockG 2).ends (tag e) = Prod.map id id ((blockG k).ends e) := by
  by_cases hj : e.2.val = 0 <;> simp [blockG, tag, hj]

private theorem blockH_tag (e : BlockLabel k) :
    (blockH 2).ends (tag e) = Prod.map id id ((blockH k).ends e) := rfl

private theorem local_forest {G : LabelledGraph (Option (Fin 3)) (BlockLabel k)}
    {B : LabelledGraph (Option (Fin 3)) (BlockLabel 2)}
    (hends : ∀ e, B.ends (tag e) = Prod.map id id (G.ends e)) (hk : 2 ≤ k)
    (hsmall : ∀ c : Fin 3, TemplateCuts B
      (fun i j => decide (localColour 2 (by decide) (i, j) = c)))
    (hlarge : TemplateCuts B (fun _ j => decide (j = 1))) (c : Fin (k + 1)) :
    G.Forest (fun e => localColour k hk e = c) := by
  have tag_inj (e f : BlockLabel k) (he : localColour k hk e = c)
      (hf : localColour k hk f = c) (ht : tag e = tag f) : e = f := by
    have hgroup : e.1 = f.1 := congrArg (fun p : BlockLabel 2 => p.1) ht
    have hcopy := congrArg (fun p : BlockLabel 2 => p.2.val) ht
    have hce := congrArg Fin.val he
    have hcf := congrArg Fin.val hf
    have hbound := e.1.isLt
    by_cases e0 : e.2.val = 0 <;> by_cases f0 : f.2.val = 0 <;>
      by_cases e1 : e.2.val = 1 <;> by_cases f1 : f.2.val = 1 <;>
      simp [tag, e0, f0] at hcopy <;>
      simp [localColour, e0, f0, e1, f1, ← hgroup] at hce hcf <;>
      exact Prod.ext hgroup (Fin.ext (by omega))
  by_cases hc : c.val < 3
  · refine forest_of_map id tag tag_inj hends ?_ (forest_of_templateCuts (hsmall ⟨c.val, hc⟩))
    intro e he
    have hce := congrArg Fin.val he
    have hnext := (nextLeaf e.1).isLt
    have hi := e.1.isLt
    by_cases e0 : e.2.val = 0 <;> by_cases e1 : e.2.val = 1 <;>
      simp [localColour, e0, e1] at hce <;> simp [tag, localColour, e0, Fin.ext_iff, hce] <;>
      omega
  · refine forest_of_map id tag tag_inj hends ?_ (forest_of_templateCuts hlarge)
    intro e he
    have hce := congrArg Fin.val he
    have hnext := (nextLeaf e.1).isLt
    have hi := e.1.isLt
    by_cases h0 : e.2.val = 0
    · simp [localColour, h0] at hce
      omega
    · simp [tag, h0]

private theorem individualG_forest (hk : 2 ≤ k) (c : Fin k) :
    (blockG k).Forest (fun e => individualGColour k hk e = c) := by
  have tag_inj (e f : BlockLabel k) (he : individualGColour k hk e = c)
      (hf : individualGColour k hk f = c) (ht : tag e = tag f) : e = f := by
    have hgroup : e.1 = f.1 := congrArg (fun p : BlockLabel 2 => p.1) ht
    have hcopy := congrArg (fun p : BlockLabel 2 => p.2.val) ht
    have hce := congrArg Fin.val he
    have hcf := congrArg Fin.val hf
    by_cases e0 : e.2.val = 0 <;> by_cases f0 : f.2.val = 0 <;>
      by_cases e1 : e.2.val = 1 <;> by_cases f1 : f.2.val = 1 <;>
      simp [tag, e0, f0] at hcopy <;>
      simp [individualGColour, e0, f0, e1, f1, ← hgroup] at hce hcf <;>
      exact Prod.ext hgroup (Fin.ext (by first | omega | (split at hce <;> omega) | (split at hcf <;> omega)))
  by_cases hc : c.val < 2
  · refine forest_of_map id tag tag_inj blockG_tag ?_
      (forest_of_templateCuts (individualG_small ⟨c.val, hc⟩))
    intro e he
    have hce := congrArg Fin.val he
    change decide (individualGColour 2 (by decide) (tag e) = ⟨c.val, hc⟩) = true
    rw [decide_eq_true_eq]
    apply Fin.ext
    by_cases e0 : e.2.val = 0
    · simpa [tag, individualGColour, e0] using hce
    · by_cases e1 : e.2.val = 1
      · simpa [tag, individualGColour, e0, e1] using hce
      · simp [individualGColour, e0, e1] at hce
        omega
  · refine forest_of_map id tag tag_inj blockG_tag ?_ (forest_of_templateCuts spokesG)
    intro e he
    have hce := congrArg Fin.val he
    by_cases h0 : e.2.val = 0
    · simp [individualGColour, h0] at hce
      split at hce <;> omega
    · simp [tag, h0]

/-- Put all block roots at a single vertex. All private vertices retain their block. -/
def wedge (B : LabelledGraph (Option (Fin 3)) (BlockLabel k)) (t : Nat) :
    LabelledGraph (Option (Fin t × Fin 3)) (SplitLabel k t) where
  ends e := Prod.map (Option.map (e.1, ·)) (Option.map (e.1, ·)) (B.ends e.2)

theorem wedge_forest {B : LabelledGraph (Option (Fin 3)) (BlockLabel k)}
    {s : SplitLabel k t → Prop} (h : ∀ b, B.Forest (fun e => s (b, e))) : (wedge B t).Forest s := by
  classical
  apply forest_iff_cuts.mpr
  rintro ⟨b, e⟩ he
  obtain ⟨p, hleft, hright, hf⟩ := forest_iff_cuts.mp (h b) e he
  let q : Option (Fin t × Fin 3) → Prop
    | none => p none
    | some (b', i) => if b' = b then p (some i) else p none
  have same (v : Option (Fin 3)) : q (v.map (b, ·)) ↔ p v := by
    cases v <;> simp [q]
  refine ⟨q, (same _).mpr hleft, fun hp => hright ((same _).mp hp), ?_⟩
  rintro ⟨b', f⟩ hs hne
  by_cases hb : b' = b
  · subst b'
    exact (same _).trans ((hf f hs (fun hfe => hne (by rw [hfe]))).trans (same _).symm)
  · have other (v : Option (Fin 3)) : q (v.map (b', ·)) ↔ p none := by
      cases v <;> simp [q, hb]
    exact (other _).trans (other _).symm

def collapseRoots : SplitVertex k t → Option (Fin t × Fin 3)
  | .inl _ => none
  | .inr v => some v

theorem splitG_forest_of_blocks {s : SplitLabel k t → Prop}
    (h : ∀ b, (blockG k).Forest (fun e => s (b, e))) : (splitG k t).Forest s := by
  refine forest_of_map collapseRoots id (fun _ _ _ _ h => h) ?_ (fun _ h => h) (wedge_forest h)
  rintro ⟨b, i, j⟩
  by_cases hj : j.val = 0 <;> simp [wedge, blockG, splitG, hj, collapseRoots]

theorem splitH_forest_of_blocks {s : SplitLabel k t → Prop}
    (h : ∀ b, (blockH k).Forest (fun e => s (b, e))) : (splitH k t).Forest s := by
  exact forest_of_map collapseRoots id (fun _ _ _ _ h => h) (fun _ => rfl)
    (fun _ h => h) (wedge_forest h)

theorem split_common_upper (hk : 2 ≤ k) (t : Nat) : (splitG k t).Colouring (splitH k t) (k + 1) :=
  ⟨fun e => localColour k hk e.2, fun c =>
    ⟨splitG_forest_of_blocks (fun _ => local_forest blockG_tag hk localG_small spokesG c),
     splitH_forest_of_blocks (fun _ => local_forest blockH_tag hk localH_small spokesH c)⟩⟩

theorem splitG_individual_upper (hk : 2 ≤ k) (t : Nat) : (splitG k t).Colouring (splitG k t) k :=
  ⟨fun e => individualGColour k hk e.2, fun c =>
    let h := splitG_forest_of_blocks (fun _ => individualG_forest hk c)
    ⟨h, h⟩⟩

theorem splitH_individual_upper (k t : Nat) : (splitH k t).Colouring (splitH k t) k := by
  refine ⟨fun e => e.2.2, ?_⟩
  intro c
  have forest : (splitH k t).Forest (fun e => e.2.2 = c) := by
    apply splitH_forest_of_blocks
    intro b
    apply forest_iff_cuts.mpr
    intro e he
    refine ⟨(· = some e.1), rfl, by simp [blockH], ?_⟩
    intro f hf hne
    have hgroup : f.1 ≠ e.1 := fun h => hne (Prod.ext h (hf.trans he.symm))
    simp [blockH, hgroup]
  exact ⟨forest, forest⟩

end Journal.Forests
