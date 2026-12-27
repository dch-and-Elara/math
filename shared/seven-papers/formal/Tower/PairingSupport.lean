import Tower.PairingDivisors

/-! Coprimality checks for the two exceptional local trivializers. -/
namespace Seven.Tower.Pairing
open Seven.Mumford
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private def euclidStep (pq : QPoly × QPoly) : QPoly × QPoly :=
  if (QPoly.trim pq.2).isEmpty then pq else (pq.2,QPoly.remainder pq.2 pq.1)

private def euclidLast (p q : QPoly) : QPoly :=
  QPoly.trim ((euclidStep^[p.length+q.length]) (p,q)).1

private def coprimeTest (p q : QPoly) : Bool :=
  match euclidLast p q with
  | [c] => decide (c ≠ 0)
  | _ => false

private theorem euclid_sound {K : Type*} [Field K] [Algebra ℚ K]
    (x : K) (v : QPoly × QPoly)
    (h : QPoly.eval x v.1 = 0 ∧ QPoly.eval x v.2 = 0) (n : ℕ) :
    QPoly.eval x ((euclidStep^[n]) v).1 = 0 ∧ QPoly.eval x ((euclidStep^[n]) v).2 = 0 := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    unfold euclidStep
    split
    · exact h
    · exact ⟨h.2,(QPoly.eval_remainder _ _ _ h.2).trans h.1⟩

private theorem coprime_sound {K : Type*} [Field K] [Algebra ℚ K]
    (x : K) {p q : QPoly} (hc : coprimeTest p q = true)
    (hp : QPoly.eval x p = 0) : QPoly.eval x q ≠ 0 := by
  intro hq
  have he := (euclid_sound x (p,q) ⟨hp,hq⟩ (p.length+q.length)).1
  have hf : QPoly.eval x (euclidLast p q) = 0 := by simpa [euclidLast] using he
  unfold coprimeTest at hc
  generalize euclidLast p q = u at hc hf
  match u with
  | [] => contradiction
  | [c] =>
    have ha : c ≠ 0 := of_decide_eq_true hc
    apply ha
    exact (algebraMap ℚ K).injective (by simpa using hf)
  | _ :: _ :: _ => contradiction

def g2 : QPoly := [361,5996/3,-3986/9,148/9,1]
def h2 : QPoly := [171,-1416,115,-6]
def g71 : QPoly := [509796/625,6074079/625,-173989/125,461/25,1]
def h71 : QPoly := [2142/125,-21387/125,-64/25,1]

/-- Derivative coefficients, starting from the linear coefficient. -/
def qDerivative (q : QPoly) : QPoly :=
  (q.drop 1).zipIdx 1 |>.map (fun (c,n) => c*n)

theorem dyadic_support {K : Type*} [Field K] [Algebra ℚ K] (x : K)
    (hx : QPoly.eval x g2 = 0) :
    QPoly.eval x f ≠ 0 ∧ QPoly.eval x P2.U ≠ 0 ∧ QPoly.eval x P4.U ≠ 0 ∧
    QPoly.eval x h2 ≠ 0 ∧ QPoly.eval x (qDerivative g2) ≠ 0 :=
  ⟨coprime_sound x (by decide +kernel) hx, coprime_sound x (by decide +kernel) hx,
    coprime_sound x (by decide +kernel) hx, coprime_sound x (by decide +kernel) hx,
    coprime_sound x (by decide +kernel) hx⟩

theorem place71_support {K : Type*} [Field K] [Algebra ℚ K] (x : K)
    (hx : QPoly.eval x g71 = 0) :
    QPoly.eval x f ≠ 0 ∧ QPoly.eval x P1.U ≠ 0 ∧ QPoly.eval x P3.U ≠ 0 ∧
    QPoly.eval x h71 ≠ 0 ∧ QPoly.eval x (qDerivative g71) ≠ 0 :=
  ⟨coprime_sound x (by decide +kernel) hx, coprime_sound x (by decide +kernel) hx,
    coprime_sound x (by decide +kernel) hx, coprime_sound x (by decide +kernel) hx,
    coprime_sound x (by decide +kernel) hx⟩

theorem branch_support {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    ∀ P ∈ [P1,P2,P3,P4], QPoly.eval x P.U = 0 →
      QPoly.eval x f ≠ 0 ∧ QPoly.eval x (qDerivative P.U) ≠ 0 := by
  intro P hP hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl <;>
    exact ⟨coprime_sound x (by decide +kernel) hx, coprime_sound x (by decide +kernel) hx⟩

/-- The three pairs of abscissa supports are disjoint over every field
extension of ℚ. The second includes both positive twists. -/
theorem source_cross_support {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    (QPoly.eval x P2.U = 0 → QPoly.eval x P4.U ≠ 0) ∧
    (QPoly.eval x P1.U = 0 → QPoly.eval x P2.U ≠ 0) ∧
    (QPoly.eval x P1.U = 0 → QPoly.eval x P3.U ≠ 0) :=
  ⟨coprime_sound x (by decide +kernel),coprime_sound x (by decide +kernel),
    coprime_sound x (by decide +kernel)⟩

theorem source_support_away_from_zero {K : Type*} [Field K] [Algebra ℚ K] :
    ∀ P ∈ [P1,P2,P3,P4], QPoly.eval (0:K) P.U ≠ 0 := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  intro P hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num [P1,P2,P3,P4,QPoly.eval]

theorem base_support :
    QPoly.eval (0:ℚ) g2 ≠ 0 ∧ QPoly.eval (0:ℚ) h2 ≠ 0 ∧
    QPoly.eval (0:ℚ) g71 ≠ 0 ∧ QPoly.eval (0:ℚ) h71 ≠ 0 := by
  norm_num [g2,h2,g71,h71,QPoly.eval]

#print axioms dyadic_support
#print axioms place71_support
#print axioms branch_support
#print axioms source_cross_support
end Seven.Tower.Pairing
