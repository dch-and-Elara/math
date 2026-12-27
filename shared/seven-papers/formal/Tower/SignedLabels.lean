import Tower.SignedBoundary
import Tower.NeighborCross

namespace Seven.Tower.Signed
open Seven.Tower.Norm Seven.Tower.Ambient Seven.Tower.RationalSites
open Seven.Tower.Pairing Seven.Tower.Pairing.NeighborPicard Seven.Tower.Primes.Data
open Seven.Descent Seven.Descent.Global Seven.Mumford
noncomputable section

variable (s : PairSeed) (r : Bool)

def eigen : Eigen (geometric s.twist) where
  u := s.sourcePoint r
  a := s.radicand r
  acts := s.sourcePoint_action r

theorem graph : Graph (s.source r) (s.sourceScale r) (eigen s r) := by
  refine ⟨?_,⟨_,s.source_identity r⟩,s.source_transport r,s.radicand_ne r,?_,
    s.source_unit r (root (s.radicand r)) (sq _),rfl⟩
  · refine ⟨(s.source r).U[1]!, (s.source r).U[0]!,?_⟩
    cases s <;> cases r <;> decide +kernel
  · exact fun x => branch_support x _ (s.source_mem r)

theorem label : cl (monic (s.source r)) = cl (Dual.label (s.source r)) := by
  have h : -(s.source r).A ≠ 0 := by
    intro he
    apply s.twist_ne
    rw [← s.source_transport r,he,zero_mul,zero_mul]
  exact (congrArg cl (s.monic_source_label r (-(s.source r).A))).trans
    (s.monic_source_squareclass r _ h)

variable (I : Involutions) (J : Input s.twist)
  (e : H (right s.twist) ≃+ Additive (Sq (K .B)))

theorem project (D : Evaluation I e) (x : (right s.twist).Classes)
    (hx : Dual.marked J.b e (s.source r) x) :
    incl _ x = forgetTwo _ (mapH (iso I s.twist) (eigen s r).lift) := by
  obtain ⟨z,hz,b,ev⟩ := D _ _ _ (graph s r)
  have eq := hx.2
  rw [J.right_inc] at eq
  change incl _ x = forgetTwo _ (e.symm (Additive.ofMul (cl (Dual.label (s.source r))))) at eq
  rw [label] at ev
  rw [eq,← ev,AddEquiv.symm_apply_apply,forget_mapH,forget_mapH,Eigen.compare _ b hz]

def ofSign (h : (eigen s r).Soluble) : (right s.twist).Classes :=
  (iso I s.twist).push ((geometric s.twist).cls (s.representative r h))

theorem recognize (D : Evaluation I e) (x : (right s.twist).Classes)
    (hx : Dual.marked J.b e (s.source r) x) :
    ∃ h, x = ofSign s r I h := by
  have eq := project s r I J e D x hx
  have h := (eigen s r).soluble (iso I s.twist) (RicNeighbor.twisted_compatible _)
    (local_bijective I _) x eq
  exact ⟨h,(eigen s r).identify _ x eq h⟩

theorem eight (D : Evaluation I e)
    (A : DescentMaps J.b.loc J.b.δ (Dual.run s))
    (natural : ∀ z, (e z).toMul = toClass A z) :
    ∃ h, Dual.marked J.b e (s.source r) (ofSign s r I h) := by
  obtain ⟨x,y,hx,hy⟩ := Dual.both J.b A e natural
  have H : ∃ z, Dual.marked J.b e (s.source r) z := by
    cases r
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
  obtain ⟨z,hz⟩ := H
  obtain ⟨h,rfl⟩ := recognize s r I J e D z hz
  exact ⟨h,hz⟩

end
#print axioms graph
#print axioms recognize
#print axioms eight
end Seven.Tower.Signed
