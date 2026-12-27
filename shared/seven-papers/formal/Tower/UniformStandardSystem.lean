import Tower.UniformStandardKummer

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.FixedField
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.Curves Seven.Tower.PacketBridge
noncomputable section
set_option maxHeartbeats 900000

/-- Apply the general Richelot theorem to the checked polynomial and
kernel certificate, then use its charts for every rational twist. -/
def RationalTwistCharts.ofTheorems (R : Isogeny.RichelotTheorem) (K : Isogeny.KummerTheorem)
    (J : ∀ d : ℤ, ∀ hd : (d : ℚ) ≠ 0,
      Isogeny.EtaleChecks (twisted_compatible (d : ℚ)) .J d
        ((Isogeny.concreteGeometry R).leftChart K _ hd).squareclasses)
    (B : ∀ d : ℤ, ∀ hd : (d : ℚ) ≠ 0,
      Isogeny.EtaleChecks (RicNeighbor.twisted_compatible (d : ℚ)) .B d
        ((Isogeny.concreteGeometry R).rightChart K _ hd).squareclasses)
    (mwJ : ∀ t : ℚ, t ≠ 0 → Module.Finite ℤ (Points (left t)))
    (mwB : ∀ t : ℚ, t ≠ 0 → Module.Finite ℤ (Points (right t)))
    (redJ : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (left t).Classes)
    (redB : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (right t).Classes) : RationalTwistCharts :=
  ⟨Isogeny.concreteGeometry R,K,J,B,mwJ,mwB,redJ,redB⟩

/-- The local norm input can also be obtained from the integral
base-change theorem, using the determinant identities in Lean. -/
theorem CompletionArithmetic.ofIntegral (D : CompletionDecompositionTheorem)
    (C : UnramifiedQuadraticClassification)
    (I : ∀ {a p} [Fact p.Prime] (Q : FreshFactor a p) (f : ℕ),
      Nat.card Q.k = p^f → Nonempty (IntegralExtensions Q f)) : CompletionArithmetic where
  decomposition := D
  classify := C
  norm Q f h := (Classical.choice (I Q f h)).normData

/-- The point geometry of one common family of Jacobians, before
choosing any finite collection of new primes. -/
structure StandardSystemGeometry where
  twists : RationalTwistCharts
  oldJ : RecordedClosedPoints twists.j
  oldB : RecordedClosedPoints twists.b
  fresh : FreshKummerTheorem twists

namespace StandardSystemGeometry
variable (G : StandardSystemGeometry) (A : CompletionArithmetic) {B : Built} (F : FullPrimeFamily B)

abbrev seed := G.twists.seed F.family.D

theorem seed_image (l : ℕ) :
    (G.seed F).b.oldImage l = G.oldB.oldCharts.E.image 1 l :=
  (G.twists.seed_b_image F.family.D l).trans (G.oldB.oldImage 1 one_ne_zero l)

section Prime
variable (d : ℤ) (nd : d ≠ 0) {p : ℕ} (hp : F.family.D.good p)

private def localJ :
    LocalEtaleKummer (G.twists.j d nd) (F.family.D.prime p hp) 2 (inertProjection F hp) := by
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  exact (Classical.choice (G.fresh.inert d nd p (inertFactor F hp)
    (good_odd F hp) (twist_separable .J d nd p) (A.norms F p hp).inert)).project (inert_localDim F hp)

private def localB :
    let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
    PairedNormChart (markedFactor F hp) (otherFactor F hp) (G.twists.b d nd) (split_localDim F hp) := by
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  exact Classical.choice (G.fresh.split d nd p (markedFactor F hp) (otherFactor F hp)
    (good_odd F hp) (twist_separable .B d nd p) (A.norms F p hp).split (split_localDim F hp))

end Prime

section Batch
variable {n : ℕ} (f : Index n → ℕ) (d : ℤ) (nd : d ≠ 0)
  (good : ∀ i, F.family.D.good (f i))

def completion :
    CompletionBatch F G.oldJ.oldCharts.E G.oldB.oldCharts.E f d (d : ℚ) good where
  twist_eq := rfl
  I := G.twists.input _ (Int.cast_ne_zero.mpr nd)
  j := G.twists.j d nd
  b := G.twists.b d nd
  jOld := G.oldJ.oldImage d nd
  bOld := G.oldB.oldImage d nd
  first i := G.localJ A F d nd (good i)
  second i := by
    let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
    exact (G.localB A F d nd (good i)).full.project (split_localDim F (good i))

theorem completion_points :
    ((G.completion A F f d nd good).toPacket (A.norms F)).LocalPoints (completionFrames F (A.roots F)) := by
  intro i
  let p := f i
  let hp := good i
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  let H := G.localB A F d nd hp
  change ((A.roots F p hp).frame F hp).Points d
    ((H.full.project (m := 3) (split_localDim F hp)).fresh (splitSquares F hp)).image
  exact H.conjugate.framePoints F hp (A.norms F p hp) (A.quadratic F p hp)

def completionAt {t : ℚ} (e : (d : ℚ) = t) :
    CompletionBatch F G.oldJ.oldCharts.E G.oldB.oldCharts.E f d t good :=
  e ▸ G.completion A F f d nd good

theorem completionAt_points {t : ℚ} (e : (d : ℚ) = t) :
    ((G.completionAt A F f d nd good e).toPacket (A.norms F)).LocalPoints
      (completionFrames F (A.roots F)) := by
  subst t
  exact G.completion_points A F f d nd good

end Batch

section Probe
variable {p q : ℕ} (hp : F.family.D.good p) (hq : F.family.D.good q)

theorem probe_nonzero (F : FullPrimeFamily B) {p q : ℕ}
    (hp : F.family.D.good p) (hq : F.family.D.good q) : (↑(p*q):ℤ) ≠ 0 :=
  Int.natCast_ne_zero.mpr (mul_ne_zero (F.family.D.prime _ hp).ne_zero (F.family.D.prime _ hq).ne_zero)

theorem probe_once (F : FullPrimeFamily B) {p q : ℕ}
    (hp : F.family.D.good p) (hq : F.family.D.good q) (ne : p ≠ q) (i : Index 1) :
    let l := twoPrimes p q i
    (l : ℤ) ∣ (↑(p*q) : ℤ) ∧ ¬(l : ℤ)^2 ∣ (↑(p*q) : ℤ) :=
  once (sameTypeBatch F hp hq ne) i (probe_abs p q)

def probe : CompletedProbe F G.oldJ.oldCharts.E G.oldB.oldCharts.E hp hq :=
  G.completion A F (twoPrimes p q) _ (probe_nonzero F hp hq) (two_good F hp hq)

theorem probe_points :
    ((G.probe A F hp hq).toPacket (A.norms F)).LocalPoints (completionFrames F (A.roots F)) :=
  G.completion_points A F _ _ (probe_nonzero F hp hq) (two_good F hp hq)

theorem probe_old (l : ℕ) (hl : l = 0 ∨ l ∈ oldPlaces false false) :
    let P := G.probe A F hp hq
    P.j.oldImage l = G.oldJ.oldCharts.E.image 1 l ∧
      P.b.oldImage l = (G.seed F).b.oldImage l := by
  let P := G.probe A F hp hq
  exact ⟨(P.jOld l).trans (sameTypeEvaluation F hp hq G.oldJ.oldCharts.E l hl),
    ((P.bOld l).trans (sameTypeEvaluation F hp hq G.oldB.oldCharts.E l hl)).trans (G.seed_image F l).symm⟩

end Probe

section Selected
variable (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool)

include hs in
theorem selected_nonzero : twist F.family.D S u v ≠ 0 := by
  rw [← Int.natAbs_ne_zero,twist_abs F.family.D S hs u v]
  have base : (baseTwist u v).natAbs ≠ 0 := by cases u <;> cases v <;> decide
  exact mul_ne_zero base (Finset.prod_ne_zero_iff.mpr (fun i _ => (F.family.D.prime _ (family_ok F.family.D _ i).1).ne_zero))

theorem batch_once (i : Index (S.card-1+1)) :
    let p := family F.family.D (selection S hs) i
    (p : ℤ) ∣ twist F.family.D S u v ∧ ¬(p : ℤ)^2 ∣ twist F.family.D S u v :=
  selected_once hs (F.family.old_batch (selection S hs) (oldPlaces_bound u v)) i

def batch : CompletedSelected F G.oldJ.oldCharts.E G.oldB.oldCharts.E S hs u v :=
  G.completionAt A F _ _ (selected_nonzero F S hs u v) (fun i => (family_ok _ _ i).1)
    (twist_Q F.family.D S u v)

theorem batch_points :
    ((G.batch A F S hs u v).toPacket (A.norms F)).LocalPoints (completionFrames F (A.roots F)) :=
  G.completionAt_points A F _ _ (selected_nonzero F S hs u v) (fun i => (family_ok _ _ i).1)
    (twist_Q F.family.D S u v)

theorem batch_old (l : ℕ) (hl : l = 0 ∨ l ∈ oldPlaces u v) :
    let P := G.batch A F S hs u v
    P.j.oldImage l = G.oldJ.oldCharts.E.image (baseTwist u v * 941257) l ∧
      P.b.oldImage l = G.oldB.oldCharts.E.image (baseTwist u v * 941257) l := by
  let P := G.batch A F S hs u v
  let j := G.oldJ.oldCharts
  let b := G.oldB.oldCharts
  exact ⟨(P.jOld l).trans (actual_old_packet F .J j.E j.late u v S l hl),
    (P.bOld l).trans (actual_old_packet F .B b.E b.late u v S l hl)⟩

end Selected
end StandardSystemGeometry

/-- Build the input to the existing System constructor from the same
prime family, local arithmetic, and twist geometry at every place. -/
def SystemCompletionInput.ofStandard {B : Built} (F : FullPrimeFamily B)
    (A : CompletionArithmetic) (G : StandardSystemGeometry) :
    SystemCompletionInput F (G.seed F) where
  EJ := G.oldJ.oldCharts
  EB := G.oldB.oldCharts
  base := G.seed_image F
  norms := A.norms F
  roots := A.roots F
  probe _ _ hp hq _ := G.probe A F hp hq
  probe_eval _ _ hp hq _ := G.probe_points A F hp hq
  Jred := G.twists.reducedJ
  Bred := G.twists.reducedB
  batch := G.batch A F
  batch_eval := G.batch_points A F

#print axioms StandardSystemGeometry.seed_image
#print axioms StandardSystemGeometry.completion_points
#print axioms StandardSystemGeometry.probe_old
#print axioms StandardSystemGeometry.batch_old
#print axioms SystemCompletionInput.ofStandard
end
end Seven.Tower.Uniform





