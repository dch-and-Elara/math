import Network.ZeroInfoInterval

namespace Network

open Set Filter
open scoped _root_.Topology

variable {s n : ℕ} {G : Topology s n}

/-- A directed path starts at an authorized raw input. The path may
have length zero. In a pure-source diagram its initial gate is a source. -/
inductive RawReach (G : Topology s n) (i : Fin s) : Fin n → Prop
  | raw {v} : i ∈ G.raw v → RawReach G i v
  | step {v w} : w ∈ G.incoming v → RawReach G i w → RawReach G i v

def Routable (G : Topology s n) (i : Fin s) : Prop :=
  ∀ v, G.demand v = some i → RawReach G i v

theorem rawReach_iff (i : Fin s) (v : Fin n) :
    RawReach G i v ↔ i ∈ G.raw v ∨ ∃ w : G.incoming v, RawReach G i w := by
  constructor
  · intro h
    cases h with
    | raw hi => exact .inl hi
    | step hw hi => exact .inr ⟨⟨_,hw⟩,hi⟩
  · rintro (h | ⟨w,h⟩)
    · exact .raw h
    · exact .step w.property h

theorem run_eq_of_agree_reachable {A : Fin s → Type} {W : Fin n → Type}
    (f : Diagram G A W) {x y : ∀ i, A i} (v : Fin n)
    (h : ∀ i, RawReach G i v → x i = y i) :
    run G f x v = run G f y v := by
  rw [run_ports,run_ports]
  apply congrArg (f v)
  apply Prod.ext
  · funext i
    exact h i (.raw i.property)
  · funext w
    exact run_eq_of_agree_reachable f w (fun i hi => h i (.step w.property hi))
termination_by v.val
decreasing_by exact G.earlier v w w.property

def reachableRates (G : Topology s n) : Set (Rate G) :=
  {r ∈ nonnegativeRates G | ∀ i, ¬ Routable G i → r.1 i = 0}

theorem isClosed_reachableRates : IsClosed (reachableRates G) := by
  have e : reachableRates G = nonnegativeRates G ∩
      ⋂ (i : Fin s) (_ : ¬ Routable G i), (fun r : Rate G => r.1 i) ⁻¹' {0} := by
    ext r
    simp [reachableRates]
  rw [e]
  exact isClosed_nonnegativeRates.inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_singleton.preimage ((continuous_apply i).comp continuous_fst))

section Routing
variable (G) (d : Fin s → ℕ)

private def routeBits := Fintype.card ((i : Fin s) × Fin (d i))

private noncomputable def routeBitIndex : ((i : Fin s) × Fin (d i)) ≃ Fin (routeBits d) :=
  Fintype.equivFin _

variable {d}

private noncomputable def readRoute (v : Fin n)
    (z : Inputs G (fun i => Digits 2 (d i))
      (DiscreteValue G d (fun _ => routeBits d) 2 2) v)
    (i : Fin s) (k : Fin (d i)) : Fin 2 := by
  classical
  exact if hi : i ∈ G.raw v then z.1 ⟨i,hi⟩ k else
    if h : ∃ w : G.incoming v, RawReach G i w then
      (wireLabels G (G.incomingWire v _ (Classical.choose h).property)) (z.2 (Classical.choose h))
        (routeBitIndex d ⟨i,k⟩)
    else 0

/-- Each wire has one slot for each active source bit and forwards it
along an available parent path. Slots with no available value are zero. -/
noncomputable def routeCode : Discrete G d (fun _ => routeBits d) 2 2 :=
  fun v z => match h : G.demand v with
    | none => (wireLabels G h).symm (fun k =>
        let a := (routeBitIndex d).symm k
        readRoute G v z a.1 a.2)
    | some i => (demandLabels G h).symm (readRoute G v z i)

private theorem readRoute_run {x : BinarySources d} {v : Fin n} {i : Fin s}
    (h : RawReach G i v) (k : Fin (d i)) :
    readRoute G v (ports G v x (run G (routeCode G) x)) i k = x i k := by
  classical
  by_cases hi : i ∈ G.raw v
  · simp [readRoute,hi,ports]
  · have hex := (rawReach_iff i v).mp h |>.resolve_left hi
    let w := Classical.choose hex
    have hw := G.incomingWire v w w.property
    unfold readRoute
    rw [dite_eq_right hi,dite_eq_left hex]
    change wireLabels G hw (run G (routeCode G) x w) (routeBitIndex d ⟨i,k⟩) = x i k
    rw [run_ports G (routeCode G)]
    unfold routeCode
    split
    · simp only [Equiv.apply_symm_apply]
      have e : (routeBitIndex d).symm (routeBitIndex d ⟨i,k⟩) = ⟨i,k⟩ :=
        (routeBitIndex d).symm_apply_apply ⟨i,k⟩
      rw [e]
      exact readRoute_run (x := x) (Classical.choose_spec hex) k
    · rename_i j he
      simp [hw] at he
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem routeCode_exact (h : ∀ i, 0 < d i → Routable G i) :
    ZeroError G (routeCode (d := d) G) := by
  intro x v i hv
  apply (demandLabels G hv).injective
  rw [demandLabels_wanted,run_ports]
  unfold routeCode
  split
  · rename_i he
    simp [hv] at he
  · rename_i j he
    have e := Option.some.inj (he.symm.trans hv)
    subst j
    simp only [Equiv.apply_symm_apply]
    funext k
    exact readRoute_run G (x := x) (h i (Nat.zero_lt_of_lt k.isLt) v hv) k

theorem unit_route_certificate (h : ∀ i, Routable G i) :
    ∃ (c : Fin n → ℕ) (f : Discrete G (fun _ => 1) c 2 2), ZeroError G f :=
  ⟨_,routeCode G,routeCode_exact G (fun i _ => h i)⟩

end Routing

#print axioms Network.run_eq_of_agree_reachable
#print axioms Network.routeCode_exact

end Network
