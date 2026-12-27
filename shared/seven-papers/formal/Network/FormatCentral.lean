import Network.FormatDAG
import Network.FormatMasks
import Network.FormatRawLaws
import Network.FormatDefinability

namespace Network

open Set MeasureTheory
open scoped _root_.Topology

variable {s : ℕ} {S : SideInfo s} {d : Fin s → ℕ} {b : ℕ}

abbrev FormatCentralPorts (S : SideInfo s) (d : Fin s → ℕ) (b : ℕ) (i : Fin s) :=
  Block b × ((j : S i) → Block (d j))

structure FormatCentralDecoder (S : SideInfo s) (d : Fin s → ℕ) (b : ℕ) where
  decode : (i : Fin s) → FormatCentralPorts S d b i → Block (d i)

def FormatCentralFeasible (D : FormatCentralDecoder S d b) : Set (Source d × Block b) :=
  {z | ∀ i, D.decode i (z.2, fun j => z.1 j) = z.1 i}

private def formatCentralPack (i : Fin s) (z : FormatCentralPorts S d b i) :
    Inputs (formatIndexTopology S) (fun j => Block (d j))
      (fun v => Block (outputDim (formatIndexTopology S) d (fun _ => b) v)) i.succ :=
  (z.2, fun v => by
    obtain ⟨v,hv⟩ := v
    have he : v = 0 := Finset.mem_singleton.mp hv
    subst v
    exact z.1)

private def formatCentralRead (i : Fin s)
    (z : Inputs (formatIndexTopology S) (fun j => Block (d j))
      (fun v => Block (outputDim (formatIndexTopology S) d (fun _ => b) v)) i.succ) :
    FormatCentralPorts S d b i :=
  (z.2 ⟨0, Finset.mem_singleton.mpr rfl⟩, z.1)

def formatCentralMap (D : FormatCentralDecoder S d b)
    (send : Source d → Block b) : Analog (formatIndexTopology S) d (fun _ => b) :=
  Fin.cases (fun z => send fun j => z.1 ⟨j, Finset.mem_univ _⟩)
    (fun i z => D.decode i (formatCentralRead i z))

private theorem formatCentral_send_run (D : FormatCentralDecoder S d b)
    (send : Source d → Block b) (x : Source d) :
    run (formatIndexTopology S) (formatCentralMap D send) x 0 = send x := by
  rw [run_ports]
  rfl

private theorem formatCentral_decoder_run (D : FormatCentralDecoder S d b)
    (send : Source d → Block b) (x : Source d) (i : Fin s) :
    run (formatIndexTopology S) (formatCentralMap D send) x i.succ =
      D.decode i (send x, fun j => x j) := by
  rw [run_ports]
  change D.decode i (run (formatIndexTopology S) (formatCentralMap D send) x 0, fun j => x j) = _
  rw [formatCentral_send_run]

private def formatCentralRawLinear (S : SideInfo s) (d : Fin s → ℕ) (b : ℕ) :
    Source d →ₗ[ℝ] Inputs (formatIndexTopology S) (fun j => Block (d j))
      (fun v => Block (outputDim (formatIndexTopology S) d (fun _ => b) v)) 0 where
  toFun x := (fun j => x j, fun v => False.elim (Finset.notMem_empty v.val v.property))
  map_add' _ _ := Prod.ext rfl (funext fun v => False.elim (Finset.notMem_empty v.val v.property))
  map_smul' _ _ := Prod.ext rfl (funext fun v => False.elim (Finset.notMem_empty v.val v.property))

private def formatCentralPackLinear (i : Fin s) :
    FormatCentralPorts S d b i →ₗ[ℝ] Inputs (formatIndexTopology S) (fun j => Block (d j))
      (fun v => Block (outputDim (formatIndexTopology S) d (fun _ => b) v)) i.succ where
  toFun := formatCentralPack i
  map_add' _ _ := by
    refine Prod.ext ?_ ?_
    · rfl
    funext v
    obtain ⟨v,hv⟩ := v
    have he : v = 0 := Finset.mem_singleton.mp hv
    subst v
    rfl
  map_smul' _ _ := by
    refine Prod.ext ?_ ?_
    · rfl
    funext v
    obtain ⟨v,hv⟩ := v
    have he : v = 0 := Finset.mem_singleton.mp hv
    subst v
    rfl

theorem format_central_linear_of_DAG
    (g : Linear (formatIndexTopology S) d (fun _ => b))
    (hg : Exact (formatIndexTopology S) univ (fun v => g v)) :
    ∃ f : FormatHeterogeneousLinear S d b, FormatHeterogeneousExact f := by
  let f : FormatHeterogeneousLinear S d b :=
    ⟨(g 0).toLinearMap.comp (formatCentralRawLinear S d b),
      fun i => (g i.succ).toLinearMap.comp (formatCentralPackLinear i)⟩
  refine ⟨f, fun x i => ?_⟩
  have hz := hg x (fun _ _ => mem_univ _) i.succ i rfl
  have hsend : run (formatIndexTopology S) (fun v p => g v p) x 0 = f.send x := by
    rw [run_ports]
    change g 0 _ = g 0 (formatCentralRawLinear S d b x)
    apply congrArg (g 0)
    refine Prod.ext ?_ ?_
    · rfl
    funext v
    exact (Finset.notMem_empty v.val v.property).elim
  rw [run_ports] at hz
  change g i.succ (ports (formatIndexTopology S) i.succ x
      (run (formatIndexTopology S) (fun v p => g v p) x)) = x i at hz
  have he : ports (formatIndexTopology S) i.succ x (run (formatIndexTopology S) (fun v p => g v p) x) =
      formatCentralPack i (f.send x, fun j => x j) := by
    refine Prod.ext ?_ ?_
    · rfl
    funext v
    obtain ⟨v,hv⟩ := v
    have h : v = 0 := Finset.mem_singleton.mp hv
    subst v
    exact hsend
  rw [he] at hz
  exact hz

/-- The receiver constraints give one definable relation on raw messages
    and the candidate broadcast. -/
theorem format_central_feasible_definable (D : FormatDefinability)
    (f : FormatCentralDecoder S d b) (hf : ∀ i, D.Map (f.decode i)) :
    D.Rel (FormatCentralFeasible f) := by
  let A (i : Fin s) : Set (Source d × Block b) := {x | f.decode i (x.2,fun j => x.1 j) = x.1 i}
  have he : FormatCentralFeasible f = ⋂ i, A i := by ext x; simp [FormatCentralFeasible,A]
  rw [he]
  apply D.all
  intro i
  apply D.equal _ (D.comp D.fst (D.eval i))
  exact D.comp (D.pair D.snd (D.tuple fun j : S i => D.comp D.fst (D.eval j.val))) (hf i)

/-- Once the raw feasibility projection has interior, use its selected
    broadcast and the same realized-port derivative argument in either case. -/
theorem format_central_sections_of_interior (D : FormatCentralDecoder S d b)
    (hn : (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty)
    (hchoice : (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty →
      ∃ F : Source d → Block b,
        (∀ x ∈ interior (Prod.fst '' FormatCentralFeasible D), (x,F x) ∈ FormatCentralFeasible D) ∧
        ∀ V : Set (Source d), IsOpen V → V.Nonempty →
          ∃ z ∈ V, FormatRegularPoint (formatIndexTopology S) (formatCentralMap D F) z) :
    ∃ g : FormatHeterogeneousLinear S d b, FormatHeterogeneousExact g := by
  obtain ⟨F,hF,hregular⟩ := hchoice hn
  obtain ⟨x,hx⟩ := hn
  apply Exists.elim (format_exact_open_to_linear (formatIndexTopology S)
    (formatCentralMap D F) (x := x) ?_ hregular) format_central_linear_of_DAG
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  intro v i hi
  have hv : v = i.succ := by
    induction v using Fin.cases with
    | zero => change (none : Option (Fin s)) = some i at hi; simp at hi
    | succ j => exact congrArg Fin.succ (Option.some.inj hi)
  subst v
  change run (formatIndexTopology S) (formatCentralMap D F) y i.succ = y i
  rw [formatCentral_decoder_run]
  exact hF y hy i

/-- Central exactness uses the raw feasibility projection. The original
    sender only witnesses membership, while definable choice supplies the
    new sender on an open subset. -/
theorem format_central_sections (D : FormatCentralDecoder S d b)
    (μ : Measure (Source d)) (send : Source d → Block b)
    (hpos : μ {x | (x,send x) ∈ FormatCentralFeasible D} ≠ 0)
    (hthin : interior (Prod.fst '' FormatCentralFeasible D) = ∅ →
      μ (Prod.fst '' FormatCentralFeasible D) = 0)
    (hchoice : (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty →
      ∃ F : Source d → Block b,
        (∀ x ∈ interior (Prod.fst '' FormatCentralFeasible D), (x,F x) ∈ FormatCentralFeasible D) ∧
        ∀ V : Set (Source d), IsOpen V → V.Nonempty →
          ∃ z ∈ V, FormatRegularPoint (formatIndexTopology S) (formatCentralMap D F) z) :
    ∃ g : FormatHeterogeneousLinear S d b, FormatHeterogeneousExact g := by
  have hn : (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty := by
    by_contra! hn
    apply hpos
    have hsub : {x | (x,send x) ∈ FormatCentralFeasible D} ⊆ Prod.fst '' FormatCentralFeasible D :=
      fun x hx => ⟨(x,send x), hx, rfl⟩
    exact measure_mono_null hsub (hthin hn)
  exact format_central_sections_of_interior D hn hchoice

#print axioms Network.format_central_sections

end Network
