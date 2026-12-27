import Tower.UniformStandardCompletions
import Tower.UniformEtaleOld
import Tower.IsogenySeed

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.Curves
noncomputable section

/-- One global Kummer identification for each nonzero twist of the two
Jacobian realizations. Recorded evaluations use that identification. -/
structure RationalTwistCharts where
  richelot : Isogeny.Concrete
  kummer : Isogeny.KummerTheorem
  jChecks : ∀ d : ℤ, ∀ hd : (d : ℚ) ≠ 0,
    Isogeny.EtaleChecks (twisted_compatible (d : ℚ)) .J d
      (richelot.leftChart kummer _ hd).squareclasses
  bChecks : ∀ d : ℤ, ∀ hd : (d : ℚ) ≠ 0,
    Isogeny.EtaleChecks (RicNeighbor.twisted_compatible (d : ℚ)) .B d
      (richelot.rightChart kummer _ hd).squareclasses
  mwJ : ∀ t : ℚ, t ≠ 0 → Module.Finite ℤ (Points (left t))
  mwB : ∀ t : ℚ, t ≠ 0 → Module.Finite ℤ (Points (right t))
  reducedJ : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (left t).Classes
  reducedB : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (right t).Classes

namespace RationalTwistCharts
variable (G : RationalTwistCharts)

def input (t : ℚ) (ht : t ≠ 0) : Input t where
  nonzero := ht
  dual := G.richelot.duality t
  fgJ := G.mwJ t ht
  fgB := G.mwB t ht
  jbits := G.richelot.Jbits t ht
  bbits := G.richelot.Bbits t ht

def j (d : ℤ) (nd : d ≠ 0) : Etale (twisted_compatible (d : ℚ)) .J d :=
  (G.jChecks d (Int.cast_ne_zero.mpr nd)).toEtale

def b (d : ℤ) (nd : d ≠ 0) : Etale (RicNeighbor.twisted_compatible (d : ℚ)) .B d :=
  (G.bChecks d (Int.cast_ne_zero.mpr nd)).toEtale

theorem seed_scalar_one (D : Data) : scalar D false false = (1 : ℤ) :=
  (seed_eq D false false).1

def seed (D : Data) : SeedModel D false false where
  I := (seed_scalar_one D).symm ▸ G.input 1 one_ne_zero
  j := (seed_scalar_one D).symm ▸ G.j 1 one_ne_zero
  b := (seed_scalar_one D).symm ▸ G.b 1 one_ne_zero

theorem seed_b_image (D : Data) (l : ℕ) :
    (G.seed D).b.oldImage l = (G.b 1 one_ne_zero).oldImage l := by
  change (Eq.ndrec (motive := fun t => Etale (RicNeighbor.twisted_compatible t) .B 1)
    (G.b 1 one_ne_zero) (seed_scalar_one D).symm).oldImage l = _
  generalize (seed_scalar_one D).symm = e
  cases e
  rfl

end RationalTwistCharts

def realRecorded : RecordedPlace := ⟨⟨0,.inl rfl⟩,.inl rfl⟩

def finiteRecorded (p : ℕ) (hp : p.Prime) (mem : p ∈ support) : RecordedPlace :=
  ⟨⟨p,.inr hp⟩,.inr mem⟩

theorem squarePlace_recorded (l : SquarePlace) : l.val ∈ support := by
  have mem := l.property
  simp only [squarePairPlaces,support,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  tauto

theorem oldPlace_recorded {u v : Bool} {l : ℕ} (hl : l ∈ oldPlaces u v) :
    l ∈ support := (valid_oldPlaces u v).subset l hl

/-- The closed-point norm formula in a recorded Kummer chart, with the
point spaces fixed over the real and nonarchimedean base fields. -/
structure RecordedClosedPoints {a : Side} {C : ℤ → Norm.Coeff rational}
    {h : ∀ d, Compatible (C d)} (G : ∀ d, d ≠ 0 → Etale (h d) a d) where
  realPoint : Type
  finitePoint : ℕ → Type
  real : ClosedPointEvaluation ℝ (Fibre a 0) realPoint
  finite : ∀ p : ℕ, [Fact p.Prime] → ClosedPointEvaluation ℚ_[p] (Fibre a p) (finitePoint p)
  realValue : ∀ d (nd : d ≠ 0),
    (localChart realRecorded ((G d nd).ev realRecorded) ((G d nd).size realRecorded)).image =
      real.kummer (d : ℝ)
  finiteValue : ∀ p (hp : p.Prime) (mem : p ∈ support) d (nd : d ≠ 0),
    let _ : Fact p.Prime := ⟨hp⟩
    let w := finiteRecorded p hp mem
    (localChart w ((G d nd).ev w) ((G d nd).size w)).image = (finite p).kummer (d : ℚ_[p])

namespace RecordedClosedPoints
variable {a : Side} {C : ℤ → Norm.Coeff rational} {h : ∀ d, Compatible (C d)}
  {G : ∀ d, d ≠ 0 → Etale (h d) a d} (O : RecordedClosedPoints G)

def oldEvaluation : OldEvaluation a where
  realPoints := O.realPoint
  real := O.real
  finitePoints l := O.finitePoint l.val
  finite l := O.finite l.val
  image := etaleOldImage G
  real_value d nd := (etaleOldImage_at G d nd realRecorded).trans (O.realValue d nd)
  finite_value l d nd :=
    let hp := (squarePlace_fact l).out
    let mem := squarePlace_recorded l
    (etaleOldImage_at G d nd (finiteRecorded l.val hp mem)).trans (O.finiteValue l.val hp mem d nd)

def oldCharts : OldCharts a where
  E := O.oldEvaluation
  empty := by simp [oldEvaluation,etaleOldImage]
  realization d nd := ⟨C d,h d,G d nd,congrFun (etaleOldImage_eq G d nd) latePrime⟩

theorem oldImage (d : ℤ) (nd : d ≠ 0) (l : ℕ) :
    (G d nd).oldImage l = O.oldCharts.E.image d l :=
  (congrFun (etaleOldImage_eq G d nd) l).symm

theorem value_at_old (d : ℤ) (nd : d ≠ 0) {u v : Bool} {l : ℕ} (hl : l ∈ oldPlaces u v) :
    let _ : Fact l.Prime := ⟨rational_prime (oldPlace_recorded hl)⟩
    O.oldCharts.E.image d l = (O.finite l).kummer (d : ℚ_[l]) := by
  let hp := rational_prime (oldPlace_recorded hl)
  exact (etaleOldImage_at G d nd (finiteRecorded l hp (oldPlace_recorded hl))).trans
    (O.finiteValue l hp (oldPlace_recorded hl) d nd)

end RecordedClosedPoints

#print axioms RationalTwistCharts.seed
#print axioms RecordedClosedPoints.oldCharts
#print axioms RecordedClosedPoints.value_at_old
end
end Seven.Tower.Uniform


