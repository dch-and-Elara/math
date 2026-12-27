import Network.AlignPoint
noncomputable section
namespace Network.Align
open Finset
open scoped Classical
variable {I B V : Type} [Fintype I] [Fintype B]

def mask (p : I → Prop) : Mat I I where
  toFun x i := if p i then x i else 0
  map_add' x y := by ext i; by_cases h : p i <;> simp [h]
  map_smul' a x := by ext i; by_cases h : p i <;> simp [h]

omit [Fintype I] in
@[simp] theorem mask_apply (p : I → Prop) (x : Vec I) (i : I) :
    mask p x i = if p i then x i else 0 := rfl

theorem mask_orth (p : I → Prop) : Orth (mask p) := by
  constructor
  · intro x; ext i; by_cases h : p i <;> simp [h]
  · intro x y; apply sum_congr rfl; intro i _; by_cases h : p i <;> simp [h]

theorem mask_bound (p : I → Prop) : Bound (mask p) 1 := by
  intro z
  rw [one_pow,one_mul]
  apply sum_le_sum
  intro i _
  by_cases h : p i <;> simp [h, sq_nonneg]

theorem bound_comp {J : Mat I B} {D : Type} [Fintype D] {T : Mat B D}
    {a b : ℝ} (ht : Bound T a) (hj : Bound J b) : Bound (T.comp J) (a*b) := by
  intro z
  rw [mul_pow,mul_assoc]
  exact (ht _).trans (mul_le_mul_of_nonneg_left (hj _) (sq_nonneg a))

/-- Finite-dimensional SVD facts. The first is the factorization
    A=(1+JJ*)^(1/2), F=A^(-1)J. The second is SVD on the domain U. -/
structure SVD : Prop where
  normalize : ∀ {I B : Type} [Fintype I] [Fintype B] (J : Mat I B),
    ∃ (A : Mat B B) (F : Mat I B), J = A.comp F ∧ Bound F 1 ∧ hs A ≤ size B + hs J
  ideal : ∀ {I B : Type} [Fintype I] [Fintype B] (A : Mat B B) (J : Mat I B) (τ : ℝ),
    Bound J τ → hs (A.comp J) ≤ τ^2 * hs A
  cut : ∀ {I B : Type} [Fintype I] [Fintype B] (F : Mat I B) (U : Mat I I), Orth U →
    ∀ τ : ℝ, 0 < τ → ∃ (T : Mat B I) (P : Mat I I), Orth P ∧
    U.comp P = P ∧ Bound T τ⁻¹ ∧ Bound (F.comp P) τ ∧ T.comp (F.comp U) = U - P

def own (g : I → V) (v : V) : Mat I I := mask fun i => g i = v
def unknown (S : SideGraph V) (g : I → V) (v : V) : Mat I I := mask fun i => g i ∉ S v

omit [Fintype I] in
theorem small_side {S : SideGraph V} {g : I → V} {v : V} {P : Mat I I}
    (h : (unknown S g v).comp P = P) (z : Vec I) (j : I) (hj : g j ∈ S v) : P z j = 0 := by
  have he : unknown S g v (P z) j = P z j := congrArg (fun l : Mat I I => l z j) h
  simpa [unknown,hj] using he.symm

variable {S : SideGraph V} {g : I → V} {c : Code S g B} {s W ε : ℝ}
abbrev Frame.J (p : Frame c s W ε) := first (encG c) p.t p.x

structure Normalized (p : Frame c s W ε) where
  A : Mat B B
  F : Mat I B
  he : p.J = A.comp F
  op : Bound F 1
  trace : hs A ≤ 2*W*s

theorem normalize (H : SVD) (p : Frame c s W ε) : Nonempty (Normalized p) := by
  obtain ⟨A,F,h,hb,ht⟩ := H.normalize p.J
  exact ⟨⟨A,F,h,hb,ht.trans (by linarith only [p.output,p.frob])⟩⟩

theorem cut (H : SVD) (p : Frame c s W ε) (f : Normalized p) (v : V)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (T : Mat B I) (P : Mat I I), Orth P ∧
      (unknown S g v).comp P = P ∧ Bound T τ⁻¹ ∧
      hs (p.J.comp P) ≤ τ^2*(2*W*s) ∧
      T.comp (f.F.comp (unknown S g v)) = unknown S g v - P := by
  obtain ⟨T,P,hp,hu,ht,hb,he⟩ := H.cut f.F (unknown S g v) (mask_orth _) τ hτ
  refine ⟨T,P,hp,hu,ht,?_,he⟩
  rw [f.he,LinearMap.comp_assoc]
  exact (H.ideal f.A _ τ hb).trans (mul_le_mul_of_nonneg_left f.trace (sq_nonneg _))

#print axioms cut
end Network.Align