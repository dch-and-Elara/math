import Tower.ComparePic

namespace Seven.Tower.Compare
open Seven.Tower.Norm Seven.Characters Primes.Data
noncomputable section

namespace Presentation
variable {G : Type} [Group G] [TopologicalSpace G]
  {P : Presentation G} {d : ℚ} {n : ℕ} (Q : Quotient (P.coeff d) n)
  {E : IntermediateField ℚ L} (U : Presentation E.fixingSubgroup)

structure Kernel where
  mem_iff : ∀ g, Q.π g = 0 ↔ P.abs g ∈ E.fixingSubgroup
  lift : ∀ s : E.fixingSubgroup, ∃ g, P.abs g = s.val
  upper : ∀ s : E.fixingSubgroup, U.abs s = s.val

namespace Kernel

variable {Q U} (H : Kernel Q U)

def grp : Q.H ≃* E.fixingSubgroup := by
  let f : Q.H →* E.fixingSubgroup :=
    { toFun := fun g => ⟨P.abs g.val,(H.mem_iff g.val).mp g.property⟩
      map_one' := Subtype.ext (map_one P.abs)
      map_mul' x y := Subtype.ext (map_mul P.abs x.val y.val) }
  refine MulEquiv.ofBijective f ⟨fun x y e => Subtype.ext (P.embedding.injective ?_),?_⟩
  · exact congrArg Subtype.val e
  · intro s
    obtain ⟨g,hg⟩ := H.lift s
    exact ⟨⟨g,(H.mem_iff g).mpr (hg.symm ▸ s.property)⟩,Subtype.ext hg⟩

theorem grp_val (g : Q.H) : (H.grp g).val = P.abs g.val := rfl

theorem symm_val (g : E.fixingSubgroup) : P.abs (H.grp.symm g).val = g.val :=
  congrArg Subtype.val (H.grp.apply_symm_apply g)

def global : GlobalIso Q.onField (U.coeff d) where
  grp := H.grp
  continuous := (Topology.IsEmbedding.subtypeVal.continuous_iff).mpr
    (P.embedding.continuous.comp continuous_subtypeVal)
  continuous_inv := (Topology.IsEmbedding.subtypeVal.continuous_iff).mpr
    (P.embedding.continuous_iff.mpr (by
      change Continuous (fun g : E.fixingSubgroup => P.abs (H.grp.symm g).val)
      simp only [H.symm_val]
      exact continuous_subtypeVal))
  coeff := AddEquiv.refl _
  equivariant g x := by
    change signed d (P.abs g.val) x = signed d (U.abs (H.grp g)) x
    rw [H.upper,H.grp_val]

abbrev Chart (v : P.V) (i : Cube n) (w : U.V) :=
  FieldMatch E (P.incl v) (U.incl w) (fun g => P.abs (P.res v g)) (P.abs (Q.lift i))

def localGroup {v : P.V} {i : Cube n} {w : U.V} (m : Chart (Q:=Q) (U:=U) v i w) :
    U.sites.Gv w ≃ Q.trivialAt v :=
  m.aut.trans (Equiv.subtypeEquivRight fun g => (H.mem_iff (P.res v g)).symm)

set_option maxHeartbeats 650000 in
theorem local_test {v : P.V} {i : Cube n} {w : U.V}
    (m : Chart (Q:=Q) (U:=U) v i w) {z : Q.H → Q.onField.M} (hz : Crossed Q.onField z) :
    LocalTest Q.onField (v,i) z ↔ LocalTest (U.coeff d) w (H.global.push z) := by
  let s := H.grp.symm m.adjust
  let gmap : U.sites.Gv w ≃ Q.localSites.Gv (v,i) := H.localGroup m
  let j : Q.onField.L (v,i) ≃+ (U.coeff d).L w := m.picEquiv d
  refine H.global.test_conj (v := (v,i)) (w := w) hz s gmap j ?_ ?_ ?_ ?_
  · intro g
    apply Subtype.ext
    apply P.embedding.injective
    change P.abs (Q.lift i * P.res v (m.aut g).val * (Q.lift i)⁻¹) =
      P.abs (s.val * (H.grp.symm (U.res w g)).val * s.val⁻¹)
    simp only [map_mul,map_inv,show P.abs s.val = m.adjust.val from H.symm_val _,
      H.symm_val]
    have h := m.restriction (fun t => U.abs (U.res w t)) (P.commutes v) (U.commutes w) g
    simpa only [H.upper] using h
  · intro x
    change m.picEquiv d (Jacobian.send (P.incl v)
      (signed d (P.abs (Q.lift i)⁻¹) (signed d (P.abs s.val) x))) =
      Jacobian.send (U.incl w) x
    rw [map_inv,show P.abs s.val = m.adjust.val from H.symm_val _]
    exact m.pic_embed d x
  · intro g x
    exact m.pic_act d (fun t => U.abs (U.res w t)) (P.commutes v) (U.commutes w) g x
  · exact Q.fieldEquivariant (v,i)

/-- Both directions of coverage are used. The lift in the second direction
can be replaced by the chosen representative of its quotient coordinate. -/
def classes
    (cover : (∀ (v : P.V) (a : G), ∃ w : U.V, Nonempty
      (FieldMatch E (P.incl v) (U.incl w) (fun g => P.abs (P.res v g)) (P.abs a))) ∧
      (∀ w : U.V, ∃ (v : P.V) (a : G), Nonempty
        (FieldMatch E (P.incl v) (U.incl w) (fun g => P.abs (P.res v g)) (P.abs a)))) :
    Q.onField.Classes ≃+ (U.coeff d).Classes :=
  H.global.classes (fun z hz => by
    constructor
    · intro h w
      obtain ⟨v,a,⟨m⟩⟩ := cover.2 w
      have ha : P.abs (Q.lift (Q.π a)) * (P.abs a)⁻¹ ∈ E.fixingSubgroup := by
        rw [← map_inv,← map_mul,← H.mem_iff,Q.mul,Q.proj,Q.inv,cube_add_self]
      exact (H.local_test (m.changeLift _ ha) hz).mp (h (v,Q.π a))
    · rintro h ⟨v,i⟩
      obtain ⟨w,⟨m⟩⟩ := cover.1 v (Q.lift i)
      exact (H.local_test m hz).mpr (h w))

end Kernel
end Presentation
end
end Seven.Tower.Compare
