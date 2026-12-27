import Tower.NormExact
import Tower.NormProfile

open NumberField
namespace Seven.Tower.Norm
open Primes
noncomputable section
attribute [local instance] Primes.Data.normNumberField

theorem Branch.norm_nonzero {A B U : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup U] {D : Data} {n : ℕ} {q : Points A B U} (h : Branch D n q)
    (avoid : ¬ D.good 85121) : Nat.card q.N.ker ≠ 0 := by
  have hn : q.i h.a ≠ 0 := fun e => h.nondivisible avoid (e.symm ▸ (twice U).range.zero_mem)
  have hc := two_card _ hn (h.two avoid)
  have : Finite (twice U).ker := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  have le : q.N.ker ≤ (twice U).ker := by
    intro x hx
    have e := q.rn x
    rw [AddMonoidHom.mem_ker.mp hx,map_zero] at e
    simpa [AddMonoidHom.mem_ker,twice,two_smul] using e.symm
  have : Finite q.N.ker := Finite.of_injective (Set.inclusion le) (Set.inclusion_injective le)
  exact Nat.card_pos.ne'

namespace Coeff
variable {S : Sites} (C : Coeff S) (χ : S.G → Bool)

/-- Geometric and literature inputs at one level. Both Selmer groups
and both point maps are the ones constructed from this coefficient system. -/
structure Arithmetic (D : Data) (n : ℕ) (V : Type) [Fintype V] where
  branch : Branch D (n+1) (C.global χ).q
  finN : Finite (C.forward χ).Sel
  finR : Finite (C.backward χ).Sel
  pairing : Finite C.Classes → Finite (C.twist χ).Classes →
    Finite (C.induced χ).Classes → Pairings (C.quadratic χ)
  support : Support (D.K n) V
  site : V → S.V
  volume : support.Volume (fun v => C.completion χ (site v))
  torsion : ∀ v, Finite (twice (C.completion χ (site v)).B).ker

namespace Arithmetic
variable {C χ} {D : Data} {n : ℕ} {V : Type} [Fintype V] (H : C.Arithmetic χ D n V)

def step : Step D n V C.Classes (C.twist χ).Classes (C.induced χ).Classes :=
  let _ := H.finN
  let _ := H.finR
  { sha := C.quadratic χ
    pts := C.global χ
    branch := H.branch
    forward := (C.forward χ).sequence
    backward := (C.backward χ).sequence
    components := H.pairing
    support := H.support
    places := fun v => C.completion χ (H.site v)
    volume := H.volume
    torsion := H.torsion }

/-- Proposition 2.1 of Bhargava et al. before cancellation of either
point kernel. The chosen support must contain all nonunit local factors. -/
def isogeny_formula : Prop :=
  (∏ v, Support.ratio (C.completion χ (H.site v))) *
    (Nat.card (C.backward χ).Sel : ℝ) * Nat.card (C.global χ).q.N.ker =
    (Nat.card (C.forward χ).Sel : ℝ) * Nat.card (C.global χ).q.R.ker

theorem formula (avoid : ¬ D.good 85121) (hf : H.isogeny_formula) :
    H.step.SelmerFormula := by
  intro e
  change Nat.card (C.global χ).q.N.ker = Nat.card (C.global χ).q.R.ker at e
  unfold isogeny_formula at hf
  rw [← e] at hf
  have hn : (Nat.card (C.global χ).q.N.ker : ℝ) ≠ 0 := by
    exact_mod_cast H.branch.norm_nonzero avoid
  exact mul_right_cancel₀ hn hf

theorem order [Finite C.Classes] [Finite (C.twist χ).Classes]
    [Finite (C.global χ).A] [Finite (C.global χ).B]
    (avoid : ¬ D.good 85121) (hf : H.isogeny_formula)
    (d : ℕ) (hd : 2 ≤ d) (hv : ∏ v, (C.completion χ (H.site v)).idx = 2^d) :
    Nat.card (C.induced χ).Classes =
      Nat.card C.Classes * Nat.card (C.twist χ).Classes * 2^(d-2) := by
  let _ : Finite H.step.pts.A := (inferInstance : Finite (C.global χ).A)
  let _ : Finite H.step.pts.B := (inferInstance : Finite (C.global χ).B)
  exact H.step.order avoid (H.formula avoid hf) d hd hv

theorem fresh_order (j : ℕ) (K : C.Arithmetic χ D (j+2) V)
    [Finite C.Classes] [Finite (C.twist χ).Classes]
    [Finite (C.global χ).A] [Finite (C.global χ).B]
    (avoid : ¬ D.good 85121) (hf : K.isogeny_formula)
    (signs : Signs (D.P j) ∧ Signs (D.Q j)) (loc : K.step.Higher j) :
    Nat.card (C.induced χ).Classes =
      Nat.card C.Classes * Nat.card (C.twist χ).Classes * 2^(2^(j+3)-2 : ℕ) := by
  have h := K.step.indices_higher j avoid signs loc
  rw [Step.contribution_eq] at h
  apply K.order avoid hf (2^(j+3)) _ h
  rw [pow_succ]
  have h0 : 0 < 2^(j+2) := by positivity
  omega

end Arithmetic
end Coeff
end
#print axioms Coeff.Arithmetic.step
#print axioms Coeff.Arithmetic.formula
#print axioms Coeff.Arithmetic.fresh_order
end Seven.Tower.Norm
