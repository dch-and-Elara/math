import Tower.PacketSelect
import Tower.PacketParity
import Tower.NormCorankArithmetic

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.PacketBridge
open Seven.Tower.SignAction (seed)
noncomputable section

variable {B : Built} {F : FullPrimeFamily B}

/-- Raw local charts for the odd-degree descent. The two-prime auxiliary
twists use the same chart at a given prime as the selected twists. -/
structure System (F : FullPrimeFamily B) (T : SeedModel F.family.D false false) where
  EJ : OldCharts .J
  EB : OldCharts .B
  base : ∀ l, T.b.oldImage l = EB.E.image 1 l
  frames : Frames F
  probe : ∀ p q, ∀ hp : F.family.D.good p, ∀ hq : F.family.D.good q, p ≠ q →
    Probe F EJ.E EB.E hp hq
  probe_pts : ∀ p q hp hq ne, (probe p q hp hq ne).LocalPoints frames
  Jred : ∀ d : ℚ, d ≠ 0 → Diagonal.Reduced (left d).Classes
  Bred : ∀ d : ℚ, d ≠ 0 → Diagonal.Reduced (right d).Classes
  batch : ∀ S, ∀ hs : Finset.Nonempty S, ∀ u v, Selected F EJ.E EB.E S hs u v
  batch_pts : ∀ S hs u v, (batch S hs u v).LocalPoints frames

namespace System
variable {T : SeedModel F.family.D false false} (R : System F T)

def root : FirstProbe F R.EJ.E R.EB.E :=
  R.probe 797 1181 F.family.D.p0.1 F.family.D.q0.1 (by decide)

theorem step {p q : ℕ} (hp : F.family.D.good p) (hq : F.family.D.good q)
    (ne : p ≠ q) (same : F.family.D.side p = F.family.D.side q)
    (edge : F.family.D.edge p q = false) :
    ∃ x, Located R.frames p hp x ∧ Located R.frames q hq x := by
  let A := R.probe p q hp hq ne
  let J := R.Jred _ A.I.nonzero
  let M := R.Bred _ A.I.nonzero
  exact close_pair R.frames R.root A (R.probe_pts _ _ hp hq ne) T R.base ne same edge J M
    (A.I.corank J M)

theorem diagonal (p : ℕ) (hp : F.family.D.good p) (x : Bool) (e : Located R.frames p hp x) :
    x = false := by
  let c := F.family.D.side p
  let v := seed c
  have hv : F.family.D.good v := F.family.good_seed c
  have hs : F.family.D.side v = c := by
    change F.family.D.side (seed c) = c
    cases c
    · exact F.family.D.p0.2
    · exact F.family.D.q0.2
  have init : Located R.frames v hv false := beacon R.frames R.root
    (R.probe_pts _ _ _ _ (by decide)) c
  obtain ⟨j,hj,hc,h⟩ := F.family.D.choose {p,v} c (fun _ => false)
  obtain ⟨ij,a⟩ := h p (by simp) hp
  obtain ⟨vj,b⟩ := h v (by simp) hv
  obtain ⟨s,ps,js⟩ := R.step hp hj ij.ne hc.symm a
  obtain ⟨t,vt,jt⟩ := R.step hv hj vj.ne (hs.trans hc.symm) b
  exact (coincide _ e ps).trans ((coincide _ js jt).trans (coincide _ vt init))

def packet (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool) :
    NonemptyData F.family S hs u v :=
  assembleSelected R.frames (R.batch S hs u v) (R.batch_pts S hs u v) R.EJ.late R.EB.late
    R.diagonal (R.batch first first_ne u v) (R.batch_pts first first_ne u v)

end System
end
#print axioms System.diagonal
#print axioms System.packet
end Seven.Tower.Curves
