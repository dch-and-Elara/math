import Design.Template

namespace Journal.Forests

open LabelledGraph

private abbrev LocalVertex (k : Nat) := Fin k ⊕ Fin 3

private def attach (b : Fin t) : LocalVertex k → SplitVertex k t
  | .inl r => .inl r
  | .inr j => .inr (b, j)

private def contract : LocalVertex k → Option (Fin 3)
  | .inl _ => none
  | .inr j => some j

private def blockView (b : Fin t) : SplitVertex k t → Option (Fin 3)
  | .inl _ => none
  | .inr (c, j) => if c = b then some j else none

private theorem blockView_here (b : Fin t) (v : LocalVertex k) :
    blockView b (attach b v) = contract v := by
  cases v <;> simp [blockView, attach, contract]

private theorem blockView_else {b c : Fin t} (h : c ≠ b) (v : LocalVertex k) :
    blockView b (attach c v) = none := by
  cases v <;> simp [blockView, attach, h]

private def localG (k : Nat) : LabelledGraph (LocalVertex k) (BlockLabel k) where
  ends e := if e.2.val = 0 then (.inr (nextLeaf e.1), .inr (prevLeaf e.1))
    else (.inr e.1, .inl (spokeRoot e.1 e.2))

private def localH (k : Nat) : LabelledGraph (LocalVertex k) (BlockLabel k) where
  ends e := (.inr e.1, .inl e.2)

private theorem localG_attach (b : Fin t) (e : BlockLabel k) :
    (splitG k t).ends (b, e) = Prod.map (attach b) (attach b) ((localG k).ends e) := by
  obtain ⟨j, r⟩ := e
  by_cases h : r.val = 0 <;> simp [splitG, localG, attach, h]

private theorem localH_attach (b : Fin t) (e : BlockLabel k) :
    (splitH k t).ends (b, e) = Prod.map (attach b) (attach b) ((localH k).ends e) := rfl

private theorem localG_contract (e : BlockLabel k) :
    (blockG k).ends e = Prod.map contract contract ((localG k).ends e) := by
  by_cases h : e.2.val = 0 <;> simp [blockG, localG, contract, h]

private theorem localH_contract (e : BlockLabel k) :
    (blockH k).ends e = Prod.map contract contract ((localH k).ends e) := rfl

private theorem localG_first (e : BlockLabel k) : ∃ j, ((localG k).ends e).1 = .inr j := by
  by_cases h : e.2.val = 0
  · exact ⟨nextLeaf e.1, by simp [localG, h]⟩
  · exact ⟨e.1, by simp [localG, h]⟩

private theorem localH_first (e : BlockLabel k) : ∃ j, ((localH k).ends e).1 = .inr j :=
  ⟨e.1, rfl⟩

/-- In a contracted ordinary block, delete an edge into the contracted root.
The component of its private endpoint can be assigned the value of the original root. -/
private def branch (B : LabelledGraph (Option (Fin 3)) (BlockLabel k))
    (s : BlockLabel k → Prop) (e : BlockLabel k) (v : Option (Fin 3)) : Prop :=
  Reach (B.Adj (fun f => s f ∧ f ≠ e)) (B.ends e).1 v

private theorem branch_same {B : LabelledGraph (Option (Fin 3)) (BlockLabel k)}
    {s : BlockLabel k → Prop} {e f : BlockLabel k} (hf : s f) (hne : f ≠ e) :
    branch B s e (B.ends f).1 ↔ branch B s e (B.ends f).2 := by
  have he : B.Adj (fun a => s a ∧ a ≠ e) (B.ends f).1 (B.ends f).2 :=
    ⟨f, ⟨hf, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => h.tail he, fun h => h.tail (adj_symm he)⟩

private def ordinaryCut (K : LabelledGraph (LocalVertex k) (BlockLabel k))
    (B : LabelledGraph (Option (Fin 3)) (BlockLabel k))
    (s : BlockLabel k → Prop) (q : Fin k → Prop) : LocalVertex k → Prop
  | .inl r => q r
  | .inr j => ∃ e r, s e ∧ (K.ends e).2 = .inl r ∧ q r ∧ branch B s e (some j)

private theorem ordinaryCut_constant {K : LabelledGraph (LocalVertex k) (BlockLabel k)}
    {B : LabelledGraph (Option (Fin 3)) (BlockLabel k)}
    (hend : ∀ e, B.ends e = Prod.map contract contract (K.ends e))
    (hleft : ∀ e, ∃ j, (K.ends e).1 = .inr j)
    {s : BlockLabel k → Prop} (hs : B.Forest s) (q : Fin k → Prop)
    {f : BlockLabel k} (hf : s f) :
    ordinaryCut K B s q (K.ends f).1 ↔ ordinaryCut K B s q (K.ends f).2 := by
  obtain ⟨j, hj⟩ := hleft f
  have hfirst : (B.ends f).1 = some j := by simp [hend, hj, contract]
  have notRoot {e : BlockLabel k} {r : Fin k} (he : s e)
      (he' : (K.ends e).2 = .inl r) : ¬ branch B s e none := by
    have hnone : (B.ends e).2 = none := by simp [hend, he', contract]
    rw [← hnone]
    exact hs e he
  cases hright : (K.ends f).2 with
  | inl r =>
    have hnone : (B.ends f).2 = none := by simp [hend, hright, contract]
    rw [hj]
    constructor
    · rintro ⟨e, r', he, her', hq, hb⟩
      by_cases hfe : f = e
      · subst e
        have hr : r' = r := Sum.inl.inj (her'.symm.trans hright)
        exact hr ▸ hq
      · rw [← hfirst] at hb
        exact (notRoot he her' (hnone ▸ (branch_same hf hfe).mp hb)).elim
    · intro hq
      exact ⟨f, r, hf, hright, hq, hfirst ▸ Reach.refl⟩
  | inr l =>
    have hlast : (B.ends f).2 = some l := by simp [hend, hright, contract]
    rw [hj]
    have step {e : BlockLabel k} {r : Fin k} (he' : (K.ends e).2 = .inl r) :
        branch B s e (some j) ↔ branch B s e (some l) := by
      have hne : f ≠ e := by
        rintro rfl
        rw [hright] at he'
        cases he'
      simpa only [hfirst, hlast] using branch_same (B := B) hf hne
    constructor
    · rintro ⟨e, r, he, hr, hq, hb⟩
      exact ⟨e, r, he, hr, hq, (step hr).mp hb⟩
    · rintro ⟨e, r, he, hr, hq, hb⟩
      exact ⟨e, r, he, hr, hq, (step hr).mpr hb⟩

private theorem glue_forests {K : LabelledGraph (LocalVertex k) (BlockLabel k)}
    {B : LabelledGraph (Option (Fin 3)) (BlockLabel k)}
    {S : LabelledGraph (SplitVertex k t) (SplitLabel k t)}
    (hattach : ∀ c e, S.ends (c, e) = Prod.map (attach c) (attach c) (K.ends e))
    (hcontract : ∀ e, B.ends e = Prod.map contract contract (K.ends e))
    (hleft : ∀ e, ∃ j, (K.ends e).1 = .inr j)
    (b : Fin t) (s : SplitLabel k t → Prop)
    (hb : K.Forest (fun e => s (b, e)))
    (hn : ∀ c, c ≠ b → B.Forest (fun e => s (c, e))) : S.Forest s := by
  apply forest_iff_cuts.mpr
  rintro ⟨c, e⟩ he
  by_cases hcb : c = b
  · subst c
    obtain ⟨p, hp₁, hp₂, hp⟩ := forest_iff_cuts.mp hb e he
    let q (r : Fin k) := p (.inl r)
    let lifted : SplitVertex k t → Prop := fun v =>
      match v with
      | .inl r => q r
      | .inr (d, j) => if d = b then p (.inr j)
        else ordinaryCut K B (fun f => s (d, f)) q (.inr j)
    have hhere (v : LocalVertex k) : lifted (attach b v) = p v := by
      cases v <;> simp [lifted, attach, q]
    have helse {d : Fin t} (hd : d ≠ b) (v : LocalVertex k) :
        lifted (attach d v) = ordinaryCut K B (fun f => s (d, f)) q v := by
      cases v <;> simp [lifted, attach, hd, ordinaryCut]
    refine ⟨lifted, ?_, ?_, ?_⟩
    · simpa only [hattach, Prod.map_fst, hhere] using hp₁
    · simpa only [hattach, Prod.map_snd, hhere] using hp₂
    · rintro ⟨d, f⟩ hf hne
      rw [hattach, Prod.map_fst, Prod.map_snd]
      by_cases hd : d = b
      · subst d
        simp only [hhere]
        exact hp f hf (fun h => hne (congrArg (fun a => (b, a)) h))
      · rw [helse hd, helse hd]
        exact ordinaryCut_constant hcontract hleft (hn d hd) q hf
  · obtain ⟨p, hp₁, hp₂, hp⟩ := forest_iff_cuts.mp (hn c hcb) e he
    have hhere (f : BlockLabel k) :
        Prod.map (blockView c) (blockView c) (S.ends (c, f)) = B.ends f := by
      rw [hattach, hcontract]
      exact Prod.ext (blockView_here c _) (blockView_here c _)
    refine ⟨p ∘ blockView c, ?_, ?_, ?_⟩
    · change p (Prod.map (blockView c) (blockView c) (S.ends (c, e))).1
      rwa [hhere]
    · change ¬p (Prod.map (blockView c) (blockView c) (S.ends (c, e))).2
      rwa [hhere]
    · rintro ⟨d, f⟩ hf hne
      by_cases hd : d = c
      · subst d
        change p (Prod.map (blockView c) (blockView c) (S.ends (c, f))).1 ↔
          p (Prod.map (blockView c) (blockView c) (S.ends (c, f))).2
        rw [hhere]
        exact hp f hf (fun h => hne (congrArg (fun a => (c, a)) h))
      · simp [hattach, blockView_else hd]

private def climb (parent : V → V) : Nat → V → V
  | 0, v => v
  | n + 1, v => climb parent n (parent v)

private theorem climb_depth (parent : V → V) (depth : V → Nat)
    (hdown : ∀ v, depth (parent v) ≤ depth v) (n : Nat) (v : V) :
    depth (climb parent n v) ≤ depth v := by
  induction n generalizing v with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (parent v)) (hdown v)

private theorem pair_unique_of_attach {K : LabelledGraph (LocalVertex k) (BlockLabel k)}
    {S : LabelledGraph (SplitVertex k 1) (SplitLabel k 1)}
    (hattach : ∀ e, S.ends (0, e) = Prod.map (attach (0 : Fin 1)) (attach 0) (K.ends e))
    (hs : S.Simple) {e f : BlockLabel k}
    (he : K.ends e = K.ends f ∨ K.ends e = (K.ends f).swap) : e = f := by
  apply congrArg Prod.snd (hs.2 (0, e) (0, f) ?_)
  rw [hattach, hattach]
  rcases he with h | h
  · exact Or.inl (congrArg (Prod.map (attach (0 : Fin 1)) (attach 0)) h)
  · right
    rw [h]
    rfl

private theorem child_forest {K : LabelledGraph V E} {s : E → Prop}
    (hunique : ∀ {e f}, K.ends e = K.ends f ∨ K.ends e = (K.ends f).swap → e = f)
    (parent : V → V) (depth : V → Nat) (child : E → V)
    (hdown : ∀ v, depth (parent v) ≤ depth v)
    (hedge : ∀ e, s e →
      (K.ends e = (child e, parent (child e)) ∨ K.ends e = (parent (child e), child e)) ∧
        depth (parent (child e)) < depth (child e)) : K.Forest s := by
  apply forest_iff_cuts.mpr
  intro e he
  let p (v : V) := ∃ n, climb parent n v = child e
  have hchild : p (child e) := ⟨0, rfl⟩
  have hparent : ¬ p (parent (child e)) := by
    rintro ⟨n, h⟩
    have hle := climb_depth parent depth hdown n (parent (child e))
    rw [h] at hle
    exact (Nat.not_le_of_lt (hedge e he).2) hle
  have hcut (f : E) (hf : s f) (hne : f ≠ e) : p (K.ends f).1 ↔ p (K.ends f).2 := by
    have hchild_ne : child f ≠ child e := by
      intro h
      apply hne
      apply hunique
      rcases (hedge f hf).1 with hf' | hf' <;> rcases (hedge e he).1 with he' | he' <;>
        rw [hf', he', h] <;> simp
    have hsame : p (child f) ↔ p (parent (child f)) := by
      constructor
      · rintro ⟨_ | n, hn⟩
        · exact (hchild_ne hn).elim
        · exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, hn⟩
    rcases (hedge f hf).1 with hf' | hf'
    · rw [hf']; exact hsame
    · rw [hf']; exact hsame.symm
  rcases (hedge e he).1 with he' | he'
  · refine ⟨p, ?_, ?_, hcut⟩ <;> rw [he']
    · exact hchild
    · exact hparent
  · refine ⟨fun v => ¬p v, ?_, ?_, fun f hf hne => not_congr (hcut f hf hne)⟩ <;> rw [he']
    · exact hparent
    · exact fun h => h hchild

private def third (i : Fin 3) : Fin 3 := if i = 2 then 0 else 2

private theorem mate_ne_center : ∀ i : Fin 3, mate i ≠ i := by decide
private theorem third_ne_center : ∀ i : Fin 3, third i ≠ i := by decide
private theorem third_ne_mate : ∀ i : Fin 3, third i ≠ mate i := by decide
private theorem eq_third : ∀ i j : Fin 3, j ≠ i → j ≠ mate i → j = third i := by decide

private theorem triangle_at_center : ∀ i : Fin 3,
    (nextLeaf i = third i ∧ prevLeaf i = mate i) ∨
    (nextLeaf i = mate i ∧ prevLeaf i = third i) := by decide

private theorem triangle_at_third : ∀ i : Fin 3,
    (nextLeaf (third i) = mate i ∧ prevLeaf (third i) = i) ∨
    (nextLeaf (third i) = i ∧ prevLeaf (third i) = mate i) := by decide

private theorem spoke_avoids_omitted (i : Fin 3) (r : Fin k) (hr : r.val ≠ 0) :
    (spokeRoot i r).val ≠ omittedRoot i := by
  by_cases h : r.val ≤ omittedRoot i <;> simp only [spokeRoot, h, ite_true, ite_false] <;> omega

private theorem mate_spoke_hits_omitted (i : Fin 3) (r : Fin k) (hr : r.val = 1) :
    (spokeRoot (mate i) r).val = omittedRoot i := by
  have ht : ∀ j : Fin 3, (if 1 ≤ omittedRoot (mate j) then 0 else 1) = omittedRoot j := by decide
  by_cases h : 1 ≤ omittedRoot (mate i) <;>
    simpa only [spokeRoot, hr, h, ite_true, ite_false, Nat.sub_self] using ht i

private def parentG (i : Fin 3) : LocalVertex k → LocalVertex k
  | .inl r => .inr (if r.val = omittedRoot i then mate i else i)
  | .inr j => .inr (if j = third i then mate i else i)

private def depthG (i : Fin 3) : LocalVertex k → Nat
  | .inl r => if r.val = omittedRoot i then 2 else 1
  | .inr j => if j = i then 0 else if j = mate i then 1 else 2

private def childG (i : Fin 3) (e : BlockLabel k) : LocalVertex k :=
  if e.2.val = 0 then .inr (if e.1 = i then third i else mate i)
  else .inl (spokeRoot e.1 e.2)

private theorem parentG_down (i : Fin 3) (v : LocalVertex k) :
    depthG i (parentG i v) ≤ depthG i v := by
  rcases v with r | j
  · by_cases h : r.val = omittedRoot i <;> simp [parentG, depthG, h, mate_ne_center]
  · by_cases hj : j = third i
    · subst j
      simp [parentG, depthG, mate_ne_center, third_ne_center, third_ne_mate]
    · simp [parentG, depthG, hj]

private theorem localG_edge (i : Fin 3) (e : BlockLabel k) (he : special i e) :
    ((localG k).ends e = (childG i e, parentG i (childG i e)) ∨
      (localG k).ends e = (parentG i (childG i e), childG i e)) ∧
    depthG i (parentG i (childG i e)) < depthG i (childG i e) := by
  obtain ⟨j, r⟩ := e
  rcases he with hj | ⟨hj, h₁⟩ | ⟨hji, hjm, h₀⟩
  · change j = i at hj
    subst j
    by_cases h₀ : r.val = 0
    · rcases triangle_at_center i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [localG, childG, parentG, depthG, h₀, ha, hb, mate_ne_center, third_ne_center,
          third_ne_mate]
    · simp [localG, childG, parentG, depthG, h₀, spoke_avoids_omitted i r h₀]
  · change j = mate i at hj
    change r.val = 1 at h₁
    subst j
    have h₀ : r.val ≠ 0 := by omega
    simp [localG, childG, parentG, depthG, h₀, mate_spoke_hits_omitted i r h₁, mate_ne_center]
  · change j ≠ i at hji
    change j ≠ mate i at hjm
    change r.val = 0 at h₀
    obtain rfl := eq_third i j hji hjm
    rcases triangle_at_third i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [localG, childG, parentG, depthG, h₀, ha, hb, mate_ne_center, third_ne_center,
        Ne.symm (third_ne_mate i)]

private def parentH (hk : 2 ≤ k) (i : Fin 3) : LocalVertex k → LocalVertex k
  | .inl _ => .inr i
  | .inr j => if j = i then .inr i else .inl ⟨if j = mate i then 1 else 0, by split <;> omega⟩

private def depthH (i : Fin 3) : LocalVertex k → Nat
  | .inl _ => 1
  | .inr j => if j = i then 0 else 2

private def childH (i : Fin 3) (e : BlockLabel k) : LocalVertex k :=
  if e.1 = i then .inl e.2 else .inr e.1

private theorem parentH_down (hk : 2 ≤ k) (i : Fin 3) (v : LocalVertex k) :
    depthH i (parentH hk i v) ≤ depthH i v := by
  rcases v with r | j
  · simp [parentH, depthH]
  · by_cases h : j = i <;> simp [parentH, depthH, h]

private theorem localH_edge (hk : 2 ≤ k) (i : Fin 3) (e : BlockLabel k) (he : special i e) :
    ((localH k).ends e = (childH i e, parentH hk i (childH i e)) ∨
      (localH k).ends e = (parentH hk i (childH i e), childH i e)) ∧
    depthH i (parentH hk i (childH i e)) < depthH i (childH i e) := by
  obtain ⟨j, r⟩ := e
  rcases he with hj | ⟨hj, h₁⟩ | ⟨hji, hjm, h₀⟩
  · change j = i at hj
    subst j
    simp [localH, childH, parentH, depthH]
  · change j = mate i at hj
    change r.val = 1 at h₁
    subst j
    have hr : r = ⟨1, by omega⟩ := Fin.ext h₁
    simp [localH, childH, parentH, depthH, mate_ne_center, hr]
  · change j ≠ i at hji
    change j ≠ mate i at hjm
    change r.val = 0 at h₀
    have hr : r = ⟨0, by omega⟩ := Fin.ext h₀
    simp [localH, childH, parentH, depthH, hji, hjm, hr]

private theorem special_localG (i : Fin 3) : (localG k).Forest (special i) :=
  child_forest (pair_unique_of_attach (localG_attach 0) (splitG_simple k 1))
    (parentG i) (depthG i) (childG i) (parentG_down i) (localG_edge i)

private theorem special_localH (hk : 2 ≤ k) (i : Fin 3) : (localH k).Forest (special i) :=
  child_forest (pair_unique_of_attach (localH_attach 0) (splitH_simple k 1))
    (parentH hk i) (depthH i) (childH i) (parentH_down hk i) (localH_edge hk i)

/-- The special block is a tree on the split roots and its private vertices.
All other selected block forests remain acyclic after the roots are identified. -/
theorem special_forest (hk : 2 ≤ k) (b : Fin t) (i : Fin 3) (s : SplitLabel k t → Prop)
    (hb : ∀ e, s (b, e) ↔ special i e)
    (hn : ∀ c, c ≠ b → (blockG k).CommonForest (blockH k) (fun e => s (c, e))) :
    (splitG k t).CommonForest (splitH k t) s :=
  ⟨glue_forests localG_attach localG_contract localG_first b s
      (forest_mono (special_localG i) (fun e => (hb e).mp)) (fun c hc => (hn c hc).1),
    glue_forests localH_attach localH_contract localH_first b s
      (forest_mono (special_localH hk i) (fun e => (hb e).mp)) (fun c hc => (hn c hc).2)⟩

#print axioms special_forest

end Journal.Forests
