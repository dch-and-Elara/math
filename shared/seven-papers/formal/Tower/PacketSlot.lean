import Tower.PacketFrame
import Tower.PacketArchive

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.SignAction (nonsquare)
noncomputable section
variable {B : Built} {F : FullPrimeFamily B}

def Frames (F : FullPrimeFamily B) :=
  ∀ p, ∀ hp : F.family.D.good p, @Frame p ⟨F.family.D.prime p hp⟩

variable (W : Frames F) {p : ℕ} {hp : F.family.D.good p}

def mark (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p) : Bool :=
  nonsquare (FirstPair.principal (F.family.gen p)) (F.family.split p hp).mate

def Located (p : ℕ) (hp : F.family.D.good p) (x : Bool) : Prop :=
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  let w := W p hp
  ∃ (U : Subgroup SplitCoord) (k : ℤ_[p]ˣ) (l : Bool),
    TraceModel w.T (w.inc k.val) U ∧ Nat.card U ≤ 4 ∧ branchCoord ∈ U ∧ traceCoord l ∈ U ∧
      x = (mark F hp ^^ l)

theorem coincide {x y : Bool} (hx : Located W p hp x) (hy : Located W p hp y) :
    x = y := by
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  obtain ⟨U,k,i,M,u,wu,tu,rfl⟩ := hx
  obtain ⟨V,t,j,N,v,wv,tv,rfl⟩ := hy
  exact (W p hp).transport (F.family.arithmetic p hp).1.1 k t M N u v wu wv tu tv _

namespace PacketBatch
variable {EJ : OldEvaluation .J} {EB : OldEvaluation .B}
  {u v : Bool} {n : ℕ} {f : Index n → ℕ} {d : ℤ} {t : ℚ}
  {good : ∀ i, F.family.D.good (f i)}
  (A : PacketBatch F EJ EB f d t good)
  (bch : Batch (oldPlaces u v) f)
  (abs : d.natAbs = (baseTwist u v).natAbs * ∏ j, f j)

def LocalPoints : Prop := ∀ i,
  let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
  (W (f i) (good i)).Points d (A.H i).image

variable (P : A.LocalPoints W)

include bch abs P in
theorem trace : ∀ i, ∃ l, traceCoord l ∈ (A.H i).image := by
  intro i
  let _ : Fact (f i).Prime := ⟨bch.prime i⟩
  have h := once bch i abs
  obtain ⟨k,E⟩ := (W _ (good i)).model (F.family.arithmetic _ (good i)).1.1 h.1 h.2 (P i)
  exact E.exists_trace

lemma generator (i : Index n) :
    readBit ((A.coords i).unit false (image (F.family.gen (f i)))) = mark F (good i) := by
  let s := F.family.split _ (good i)
  have x := (A.coords i).rat_unit i false
  rw [rat,s.eqn,img_mul s.left.ne_zero s.right.ne_zero,map_mul,A.residue i _ s.diff] at x
  have eq := mul_right_cancel (x.trans (sign_sq (tok (mark F (good i)))).symm)
  rw [eq,read_tok]

include P in
theorem located (tr : ∀ i, ∃ l, traceCoord l ∈ (A.H i).image) (i : Index n) :
    Located W (f i) (good i) ((A.bChart bch abs tr).diag _ _ i) := by
  let _ : Fact (f i).Prime := ⟨bch.prime i⟩
  have h := once bch i abs
  obtain ⟨k,E⟩ := (W _ (good i)).model (F.family.arithmetic _ (good i)).1.1 h.1 h.2 (P i)
  let C := A.bChart bch abs tr
  refine ⟨(A.H i).image,k,C.l i,E,C.bound i,C.branch i,C.trace i,?_⟩
  exact congrArg (· ^^ C.l i) (A.generator i)

end PacketBatch
end
#print axioms coincide
#print axioms PacketBatch.located
end Seven.Tower.Curves
