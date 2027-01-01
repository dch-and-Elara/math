import Article.Rounding

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

theorem count_iso {K : Mat I} {L : Mat J} (e : (I×I) ≃ (J×J))
    (h : ∀ x y,(graph L).Adj (e x) (e y) ↔ (graph K).Adj x y) :
    count K=count L := by
  let f : (graph K) ≃g (graph L) := ⟨e,h _ _⟩
  exact Nat.card_congr f.connectedComponentEquiv

theorem change_labels (K : Mat I) (f g : J≃I) :
    count (fun i j => K (f i) (g j))=count K := by
  apply count_iso (f.prodCongr g)
  intro x y
  simp [graph,f.injective.eq_iff,g.injective.eq_iff]

theorem swap_count (K : Mat I) : count K=count (tr K) := by
  apply count_iso (Equiv.prodComm I I)
  rintro ⟨i,j⟩ ⟨h,l⟩
  exact ⟨fun e => cross_tr (K:=tr K) e,cross_tr⟩

theorem gauge_count (K : Mat I) {r c} (u : UnitVec r) (v : UnitVec c) :
    count K=count (rephase K r c) := by
  have g : graph (rephase K r c)=graph K := by
    ext x y
    simp only [graph,rephase]
    have e := (u x.1).nz
    have f := (u y.1).nz
    have h := (v x.2).nz
    have k := (v y.2).nz
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro t
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero e f) h) k)
      linear_combination t
    intro t
    linear_combination (r x.1*r y.1*c x.2*c y.2)*t
  unfold count Component;rw [g]

theorem automorphism [NeZero q] (A : ArrayZ q I) (f : ZMod q ≃+ ZMod q) :
    count (chars (fun i j => f (A i j)))=count (chars A) := by
  unfold count Component
  rw [integer_graph,integer_graph]
  have k : graphZ (fun i j => f (A i j))=graphZ A := by
    ext x y
    simp only [graphZ,←map_add,f.injective.eq_iff]
  rw [k]

end
end PhasePowers
