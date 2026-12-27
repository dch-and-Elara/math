import Tower.ComponentTrace
import Tower.ValueCircle

namespace Seven.Tower
open Height Seven.Characters TopPair
noncomputable section

variable {T : Type} [AddCommGroup T]

def twoKer (T : Type) [AddCommGroup T] := (nsmulAddMonoidHom (α := T) 2).ker

theorem elementaryKer (x : twoKer T) : x+x = 0 := by
  apply Subtype.ext
  exact (two_smul ℕ (x:T)).symm.trans x.property

/-- The residual two-torsion in the transferred sum can be kept inside the top
group itself, without a choice of coordinates in any elementary component. -/
def residual (n : ℕ) (N : T →+ High) (R : High →+ T)
    (h : ∀ t, (2:ℕ) • ((2^n:ℕ) • t) = (2:ℕ) • R (N t)) : T →+ twoKer T :=
  (nsmulAddMonoidHom (α := T) (2^n) - R.comp N).codRestrict (twoKer T) (by
    intro t
    change (2:ℕ) • ((2^n:ℕ) • t - R (N t)) = 0
    rw [smul_sub,h,sub_self])

structure ThreePlanes (T : Type) [AddCommGroup T] where
  N : T →+ High
  R : High →+ T
  a : Alternating QZ
  b : Alternating QZ
  c : Alternating QZ
  target : T →+ T →+ QZ
  nd : ∀ x, (∀ y, target x y = 0) → x = 0
  dual : ∀ (x : High) t, a.pair x.1 (N t).1 + b.pair x.2.1 (N t).2.1 + c.pair x.2.2 (N t).2.2
    = target (R x) t

namespace ThreePlanes
variable (D : ThreePlanes T) (labels : V →+ T)

theorem adjacent (hr : ∀ w, D.R (encode w) = labels (merge w))
    (ev : T →+ V) (hev : ∀ u t, D.target (labels u) t = circle.inc (Height.dot u (ev t))) :
    ∀ t, halfBits (D.N t) = adj (ev t) := by
  intro t
  apply doubledPair_right_separates
  intro w
  apply circle.inj
  rw [merge_pair_adjoint,← hev,← hr,← D.dual]
  simp only [encode,halfBits,doubledPair,canonical circle,map_add]

def transfer {n : ℕ} (h : ∀ t, (2:ℕ) • ((2^n:ℕ) • t) = (2:ℕ) • D.R (D.N t))
    (hr : ∀ w, D.R (encode w) = labels (merge w))
    (hi : Function.Injective labels) : Height.Transfer n T (twoKer T) := by
  let ev := TopPair.evaluations circle labels D.target
  have he : ∀ u t, D.target (labels u) t = circle.inc (Height.dot u (ev t)) :=
    label_eval_of_basis D.target circle.inc labels ev
      (fun t => (circle.evaluation_eq _ _ (1,0,0) t).symm)
      (fun t => (circle.evaluation_eq _ _ (0,1,0) t).symm)
      (fun t => (circle.evaluation_eq _ _ (0,0,1) t).symm)
  exact {
    norms := D.N.prod (residual n D.N D.R h)
    res := D.R.coprod (twoKer T).subtype
    labels := labels
    ev := ev
    elementary := elementaryKer
    composite := by
      intro t
      change D.R (D.N t) + ((2^n:ℕ) • t - D.R (D.N t)) = _
      rw [add_sub_cancel]
    restrictions := by
      intro w
      change D.R (encode w) + 0 = _
      rw [add_zero,hr]
    adjoint := D.adjacent labels hr ev he
    independent := hi
    separates := separates_of_label_pairing D.target circle.inc labels ev he D.nd }

end ThreePlanes
end
#print axioms ThreePlanes.transfer
end Seven.Tower
