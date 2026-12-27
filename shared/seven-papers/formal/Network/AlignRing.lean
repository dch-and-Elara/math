import Network.AlignSequence
import Network.AlignLex
noncomputable section
namespace Network.Align
open Filter Set
open scoped _root_.Topology Classical

variable {R : Type} [Ring R]
def left (x : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun r := x*r
  map_add' _ _ := mul_add _ _ _
  map_smul' a y := (mul_assoc x y a.unop).symm

def ideal (x : R) := LinearMap.range (left x)
theorem mem_ideal (x y : R) : y ∈ ideal x ↔ ∃ z : R, x*z = y := Iff.rfl
theorem fg_ideal (x : R) : (ideal x).FG := by
  have h : ideal x = Submodule.span Rᵐᵒᵖ {x} := by
    ext y
    rw [mem_ideal,Submodule.mem_span_singleton]
    exact ⟨fun ⟨z,hz⟩ => ⟨MulOpposite.op z,hz⟩,fun ⟨z,hz⟩ => ⟨z.unop,hz⟩⟩
  rw [h]
  exact Submodule.fg_span_singleton _

/-- In a Hausdorff topological regular ring, approximating a right factor
    arbitrarily well suffices. No bound on the left multipliers is needed. -/
theorem exact_factor [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (reg : ∀ x : R, ∃ y, x*y*x=x) (a b : R)
    (h : ∀ O ∈ 𝓝 (0 : R), ∃ y : R, a-y*b ∈ O) :
    ∃ y : R, a = y*b := by
  obtain ⟨z,hz⟩ := reg b
  refine ⟨a*z,?_⟩
  let f := fun x : R => x - x*z*b
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by simp [f]
  have hf : f a = 0 := by
    by_contra hn
    have hu : {f a}ᶜ ∈ 𝓝 (f 0) := isClosed_singleton.isOpen_compl.mem_nhds
      (by simp [h0,Ne.symm hn])
    obtain ⟨y,hy⟩ := h _ ((hc.tendsto 0) hu)
    have he : f (a-y*b) = f a := by
      unfold f
      rw [sub_mul,sub_mul,mul_assoc y b z,mul_assoc y (b*z) b,hz]
      abel
    exact hy he
  exact sub_eq_zero.mp hf

abbrev Rect (X Y : Widths) := ∀ n, Mat (X.atN n) (Y.atN n)
def Bdd {X Y : Widths} (f : Rect X Y) : Prop := ∃ C : ℝ, ∀ n, Bound (f n) C
def Rect.mul {X Y Z : Widths} (a : Rect Y Z) (b : Rect X Y) : Rect X Z :=
  fun n => (a n).comp (b n)
theorem Bdd.mul {X Y Z : Widths} {a : Rect Y Z} {b : Rect X Y} (ha : Bdd a) (hb : Bdd b) :
    Bdd (Rect.mul a b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A*B,fun n => bound_comp (hA n) (hB n)⟩

def corner (X Y : Widths) : Bool → Widths
  | false => X
  | true => Y

/-- External operator-algebra interface for the two rectangular corners.
    The normalization uses trace divided by s(n), so the total trace need
    not be one. Only uniformly bounded real representatives are used. -/
structure Affiliated (X Y : Widths) (s : ℕ → ℝ) where
  R : Type
  [ring : Ring R]
  [top : TopologicalSpace R]
  [haus : T2Space R]
  [topRing : IsTopologicalRing R]
  reg : ∀ x : R, ∃ y, x*y*x=x
  dim : Dimension Rᵐᵒᵖ R
  split : Splits Rᵐᵒᵖ R
  ω : Ultrafilter ℕ
  free : (ω : Filter ℕ) ≤ atTop
  rep : ∀ i j, Rect (corner X Y i) (corner X Y j) → R
  zero : ∀ i j, rep i j 0 = 0
  mul : ∀ i j k (f : Rect (corner X Y j) (corner X Y k))
      (g : Rect (corner X Y i) (corner X Y j)), Bdd f → Bdd g →
      rep i k (Rect.mul f g) = rep j k f * rep i j g
  sub : ∀ i j (f g : Rect (corner X Y i) (corner X Y j)), Bdd f → Bdd g →
      rep i j (f-g) = rep i j f - rep i j g
  kernel : ∀ i j (f : Rect (corner X Y i) (corner X Y j)), Bdd f →
      (rep i j f = 0 ↔ Tendsto (fun n => hs (f n)/s n) ω (𝓝 0))
  measure : ∀ O ∈ 𝓝 (0 : R), ∃ δ : ℝ, 0 < δ ∧ ∀ i j
      (f : Rect (corner X Y i) (corner X Y j)), Bdd f →
      (∀ᶠ n in ω, hs (f n) ≤ δ*s n) → rep i j f ∈ O
  trace : ∀ i (p : ∀ n, (corner X Y i).atN n → Prop) (r : ℝ),
      Tendsto (fun n => population (p n) / s n) atTop (𝓝 r) →
      dim.dim (ideal (rep i i (fun n => mask (p n)))) = r

attribute [instance] Affiliated.ring Affiliated.top Affiliated.haus Affiliated.topRing

def Matricial : Prop := ∀ (X Y : Widths) (s : ℕ → ℝ), (∀ n, 0 < s n) →
  Tendsto s atTop atTop → (∃ C, ∀ n, size (X.atN n) ≤ C*s n ∧ size (Y.atN n) ≤ C*s n) →
  Nonempty (Affiliated X Y s)

#print axioms exact_factor
end Network.Align