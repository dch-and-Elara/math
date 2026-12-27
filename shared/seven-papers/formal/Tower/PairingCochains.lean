import Mathlib.Tactic
import Tower.Plane

/-! Character cochains in the Albanese–Picard calculation.
The two coordinates of an exponent pair refer to a scalar and its conjugate. -/
namespace Seven.Tower.Pairing

abbrev Bits := Bool × Bool

def bit (b : Bool) : ℤ := if b then 1 else 0
def xor (g h : Bits) : Bits := (g.1 ^^ h.1, g.2 ^^ h.2)
def swaps (g : Bits) : Bool := g.1 ^^ g.2
def exp (g h k : Bits) : ℤ := bit g.1 * (bit h.1 - bit h.2) * bit k.2

def epsilon (g h : Bits) : ℤ × ℤ :=
  (bit g.1 * (1 - bit g.2) * bit h.2, bit g.1 * bit g.2 * bit h.2)

def actExp (g : Bits) (v : ℤ × ℤ) : ℤ × ℤ :=
  if swaps g then (v.2, v.1) else v

theorem global_exponents (g h k : Bits) :
    actExp g (epsilon h k) - epsilon (xor g h) k +
      epsilon g (xor h k) - epsilon g h = (exp g h k, exp g h k) := by
  obtain ⟨a,b⟩ := g
  obtain ⟨c,d⟩ := h
  obtain ⟨e,f⟩ := k
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem rational_exponents (g h k : Bits) :
    bit h.1 * bit k.2 - bit (xor g h).1 * bit k.2 +
      bit g.1 * bit (xor h k).2 - bit g.1 * bit h.2 = 2 * exp g h k := by
  obtain ⟨a,b⟩ := g
  obtain ⟨c,d⟩ := h
  obtain ⟨e,f⟩ := k
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem common_exponent (g h k : Bool) : exp (g,g) (h,h) (k,k) = 0 := by
  simp [exp]

section Multiplicative
variable {K : Type*} [Field K]

def cochain (z zbar : K) (g h : Bits) : K :=
  z ^ (epsilon g h).1 * zbar ^ (epsilon g h).2

theorem global_coboundary_at (σ : K ≃+* K) {z zbar : K}
    (hz : z ≠ 0) (hb : zbar ≠ 0)
    (g h k : Bits)
    (hs : σ z = if swaps g then zbar else z)
    (ht : σ zbar = if swaps g then z else zbar) :
    σ (cochain z zbar h k) / cochain z zbar (xor g h) k *
        cochain z zbar g (xor h k) / cochain z zbar g h = (z * zbar) ^ exp g h k := by
  have ea (v w : ℤ × ℤ) :
      z ^ (v+w).1 * zbar ^ (v+w).2 =
        (z ^ v.1 * zbar ^ v.2) * (z ^ w.1 * zbar ^ w.2) := by
    simp only [Prod.fst_add, Prod.snd_add, zpow_add₀ hz, zpow_add₀ hb]
    ac_rfl
  have es (v w : ℤ × ℤ) :
      z ^ (v-w).1 * zbar ^ (v-w).2 =
        (z ^ v.1 * zbar ^ v.2) / (z ^ w.1 * zbar ^ w.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub, zpow_sub₀ hz, zpow_sub₀ hb, div_mul_div_comm]
  rw [mul_zpow]
  have ee := global_exponents g h k
  rw [← show z ^ (exp g h k, exp g h k).1 * zbar ^ (exp g h k, exp g h k).2 =
      z ^ exp g h k * zbar ^ exp g h k by rfl, ← ee, es, ea, es]
  unfold cochain
  rw [map_mul, map_zpow₀, map_zpow₀, hs, ht]
  by_cases e : swaps g <;> simp [actExp,e,mul_comm]

theorem global_coboundary (σ : Bits → K ≃+* K) {z zbar : K}
    (hz : z ≠ 0) (hb : zbar ≠ 0)
    (hs : ∀ g, σ g z = if swaps g then zbar else z)
    (ht : ∀ g, σ g zbar = if swaps g then z else zbar) (g h k : Bits) :
    σ g (cochain z zbar h k) / cochain z zbar (xor g h) k *
        cochain z zbar g (xor h k) / cochain z zbar g h = (z * zbar) ^ exp g h k :=
  global_coboundary_at (σ g) hz hb g h k (hs g) (ht g)

/-- Change of a local two-cochain by the coboundary of the trace witness.
Here the scalar r is the cross evaluation on the local trivializing divisor. -/
theorem trace_reduction_at (σ : K ≃+* K) {t r : K}
    (ht : t ≠ 0) (hs : 1 + t ≠ 0) (hr : r ≠ 0)
    (g h : Bits) (ha : σ t = if swaps g then t⁻¹ else t) :
    (t ^ (bit g.1 * (1 - 2 * bit g.2) * bit h.2) * r ^ (-(bit g.2 * bit h.2))) *
      (σ ((1+t) ^ bit h.2) * (1+t) ^ bit g.2 / (1+t) ^ bit (xor g h).2) =
    (((1+t) * (1+t⁻¹)) / r) ^ (bit g.2 * bit h.2) := by
  obtain ⟨a,b⟩ := g
  obtain ⟨c,d⟩ := h
  simp only [map_zpow₀, map_add, map_one, ha]
  cases a <;> cases b <;> cases d <;>
    simp [bit, swaps, xor] <;> field_simp [hs, ht, hr] <;> first | exact hs | ring

theorem trace_reduction (σ : Bits → K ≃+* K) {t r : K}
    (ht : t ≠ 0) (hs : 1 + t ≠ 0) (hr : r ≠ 0)
    (ha : ∀ g, σ g t = if swaps g then t⁻¹ else t) (g h : Bits) :
    (t ^ (bit g.1 * (1 - 2 * bit g.2) * bit h.2) * r ^ (-(bit g.2 * bit h.2))) *
      (σ g ((1+t) ^ bit h.2) * (1+t) ^ bit g.2 / (1+t) ^ bit (xor g h).2) =
    (((1+t) * (1+t⁻¹)) / r) ^ (bit g.2 * bit h.2) :=
  trace_reduction_at (σ g) ht hs hr g h (ha g)

/-- The local and global Kummer cocycles differ by the indicated signed point. -/
theorem twisted_kummer {G : Type*} [AddCommGroup G] (b : Bool) (T gT D : G)
    (h : (2 : ℕ) • gT = if b then -D else D) :
    ((if b then -gT else gT) - T) - (gT - T) = if b then D else 0 := by
  cases b
  · simp
  · simp only [ite_true] at h ⊢
    rw [two_nsmul] at h
    calc
      -gT - T - (gT - T) = -(gT + gT) := by abel
      _ = D := by rw [h, neg_neg]

end Multiplicative

#print axioms global_coboundary
#print axioms rational_exponents
#print axioms trace_reduction
#print axioms twisted_kummer
end Seven.Tower.Pairing
