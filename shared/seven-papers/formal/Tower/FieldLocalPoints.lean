import Tower.FieldCoordinate
import Tower.NormCheckedKummer

namespace Seven.Tower.Curves
open Seven.Tower.Norm Seven.Descent Seven.Descent.Global Seven.Tower.RationalSites
open Seven.Tower.Isogeny
noncomputable section
set_option maxHeartbeats 450000

variable {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum)

def Charts.jac (t : ℤ) (nt : t ≠ 0) :=
  (C.j t (Int.cast_ne_zero.mpr nt) t rfl).toEtale

/-- At a degree-one rational place the two models have isomorphic groups of
local points. The comparison is required to commute with the connecting maps
on all points, independently of which archived witnesses are used. -/
structure MatchAt (v : RecordedPlace) (t : ℤ) (nt : t ≠ 0)
    {A : Type} [AddCommGroup A] (k : A →+ Squareclasses .J v.val.val) where
  pts : Ambient.LocalPts (Ambient.left t) (Ambient.place v.val) ≃+ A
  natural : ∀ x, k (pts x) = (C.jac t nt).ev v
    (Ambient.connectLocal (Ambient.left t) (Ambient.place v.val) x)

namespace MatchAt
variable {C} {v : RecordedPlace} {t : ℤ} {nt : t ≠ 0}
    {A : Type} [AddCommGroup A] {k : A →+ Squareclasses .J v.val.val}
    (h : MatchAt C v t nt k)
include h

theorem index : (twice A).range.index = 2^dimension .J v.val.val := by
  have hi := AddSubgroup.index_map_equiv (twice (Ambient.LocalPts
    (Ambient.left t) (Ambient.place v.val))).range h.pts
  rw [← Ambient.localDim_eq .J v,← (C.jac t nt).size v]
  simpa only [twice, AddEquiv.map_range_nsmulAddMonoidHom] using hi

theorem kernel : k.ker = (twice A).range := by
  ext x
  obtain ⟨y,rfl⟩ := h.pts.surjective x
  rw [AddMonoidHom.mem_ker,h.natural,AddEquiv.map_eq_zero_iff,
    ← AddMonoidHom.mem_ker, Ambient.local_kernel]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨h.pts z,(map_nsmul h.pts 2 z).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,rfl⟩ := h.pts.surjective z
    exact ⟨u,h.pts.injective ((map_nsmul h.pts 2 u).trans hz)⟩

theorem evaluation : LocalPointFormulas k t :=
  LocalPointFormulas.ofEtale (v:=v) (C.jac t nt) k h.pts.toAddMonoidHom h.natural

end MatchAt
end
#print axioms MatchAt.index
#print axioms MatchAt.kernel
#print axioms MatchAt.evaluation
end Seven.Tower.Curves
