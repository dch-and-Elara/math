import Article
open ReadOnce Real Filter Set Topology

-- The dimension is allowed to vary with the formula. The input used
-- for each restriction really has one fewer independent fair bit.
example :
    IsLUB {z : ℝ | ∃ (A : Cube) (f : Func A) (i : A.I) (B : Cube) (c : Cut A i B),
      Read f ∧ 0 < ReadOnce.inf f i ∧
      (spectral f - (spectral (c.slice f false) + spectral (c.slice f true))/2) /
        ReadOnce.inf f i = z} (π^2/2) :=
  local_sharp.1

example {A : Cube} (f : Func A) (h : Read f) (i : A.I) (active : 0 < ReadOnce.inf f i) :
    spectral f - (spectral (ReadOnce.restrict f i false) +
      spectral (ReadOnce.restrict f i true))/2 < π^2/2 * ReadOnce.inf f i :=
  (div_lt_iff₀ active).mp (strict_upper h i active)

example {r s : ℝ} (hr : 1/2 ≤ r) (hs : 1/2 ≤ s) :
    IsGreatest {z | (r,s,z) ∈ closure triples} (P (2*r) (2*s)) ∧
      ∃ p : ℕ → Point, (∀ j, p j ∈ binaryTriples) ∧
        Tendsto p atTop (𝓝 (r,s,P (2*r) (2*s))) :=
  exact_surface hr hs

example : ∃ (A : ℕ → Cube) (f : ∀ m, Func (A m)) (i : ∀ m, (A m).I),
    (∀ m, AndOr (f m) ∧ 0 < ReadOnce.inf (f m) (i m)) ∧
    Tendsto (fun m => loss (f m) (i m) / ReadOnce.inf (f m) (i m)) atTop (𝓝 (π^2/2)) ∧
    Tendsto (fun m => ReadOnce.inf (f m) (i m)) atTop (𝓝 0) := sharp_sequence

example : ¬ (π^2/2) ∈ literal := local_sharp.2.2
example {A : Cube} (f : Func A) (h : Read f) : spectral f ≤ π^2/2 * total f := global_fei h

#print axioms ReadOnce.local_sharp
#print axioms ReadOnce.sharp_sequence
#print axioms ReadOnce.exact_surface
#print axioms ReadOnce.integral_limit
#print axioms ReadOnce.Cut.pairs
#print axioms ReadOnce.global_fei
#print axioms ReadOnce.uniform_gap

open ReadOnce Real Filter Set Topology
example (r s : ℝ) (hr : 1/2 ≤ r) (hs : 1/2 ≤ s) :
    IsGreatest {z | (r,s,z) ∈ closure triples}
    ((∫ x in (1/2:ℝ)..min r s, G (2*x)/(2*x^2)) +
     G (2*min r s)*(1/(2*min r s)-1/(r+s)) + G (r-s)/(r+s)) := (printed_surface hr hs).1
#print axioms printed_surface
#print axioms printed_gap
#print axioms original_limit

namespace ReadOnce
example {A : Cube} {f : Func A} (h : Read f) (i : A.I) (p : 0 < inf f i) :
    let r := avg f/inf f i
    let s := (1-avg f)/inf f i
    ∃ w, Axis r s w ∧ loss f i/inf f i = w + G |r-s|/(r+s) := loss_as_path h i p
example {r s w : ℝ} (h : Piecewise r s w) : w ≤ V (2*r) (2*s) := h.bound
example {r s : ℝ} (a : 1/2 ≤ r) (b : 1/2 ≤ s) :
    HasDerivWithinAt (potential r) (2*partialY (2*r) (2*s)) (Ici (1/2)) s ∧
    HasDerivWithinAt (fun t => potential t r) (2*partialY (2*r) (2*s)) (Ici (1/2)) s ∧
    G (2*r)/(r+s)^2 ≤ 2*partialY (2*r) (2*s) := partial_original a b
#print axioms loss_as_path
#print axioms Axis.control
#print axioms Piecewise.bound
#print axioms partial_cont
#print axioms partial_original
#print axioms diagonal_partial
end ReadOnce
