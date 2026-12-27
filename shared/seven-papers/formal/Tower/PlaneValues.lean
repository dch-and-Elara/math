import Tower.TopPair
namespace Seven.Tower.TopPair
open Height
open Seven.Characters (planePair doubledPair HalfCoordinates)
noncomputable section

variable {P : Type} [AddCommGroup P] (U : BinaryValues P) (A : Alternating P)

lemma first (y : Plane) : A.pair (e+e) y = U.inc (reduce4 y.2) := by
  have h : A.pair (e+e) e = 0 := by
    rw [map_add,AddMonoidHom.add_apply,A.alt,add_zero]
  rw [right A,h,off U A,smul_zero,zero_add,U.nsmul,mul_one]

lemma second (y : Plane) : A.pair (f+f) y = U.inc (reduce4 y.1) := by
  have h : A.pair (f+f) f = 0 := by
    rw [map_add,AddMonoidHom.add_apply,A.alt,add_zero]
  rw [right A,h,reverse U A,smul_zero,add_zero,U.nsmul,mul_one]

theorem canonical (w : Bit × Bit) (y : Plane) :
    A.pair (lift2 w.1,lift2 w.2) y =
      U.inc (planePair w (reduce4 y.1,reduce4 y.2)) := by
  obtain ⟨u,v⟩ := w
  rcases Seven.Characters.bit_cases u with rfl|rfl <;>
    rcases Seven.Characters.bit_cases v with rfl|rfl
  · change A.pair (lift2 0,lift2 0) y = _
    rw [show (lift2 0,lift2 0) = (0:Plane) by decide,map_zero,AddMonoidHom.zero_apply]
    simp [planePair]
  · change A.pair (lift2 0,lift2 1) y = _
    rw [show (lift2 0,lift2 1) = f+f by decide,second U A]
    simp [planePair]
  · change A.pair (lift2 1,lift2 0) y = _
    rw [show (lift2 1,lift2 0) = e+e by decide,first U A]
    simp [planePair]
  · change A.pair (lift2 1,lift2 1) y = _
    rw [show (lift2 1,lift2 1) = (e+e)+(f+f) by decide,map_add,AddMonoidHom.add_apply,
        first U A,second U A]
    simp [planePair]

variable {C T : Type} [AddCommGroup C] [AddCommGroup T]

structure Blocks (source : (High × C) →+ (High × C) →+ P) where
  a : Alternating P
  b : Alternating P
  c : Alternating P
  orth : ∀ x y, source (x,0) y =
    a.pair x.1 y.1.1 + b.pair x.2.1 y.1.2.1 + c.pair x.2.2 y.1.2.2

theorem standard {source : (High × C) →+ (High × C) →+ P}
    (b : Blocks source) (w : HalfCoordinates) (s : High × C) :
    source (encode w,0) s = U.inc (doubledPair w (halfBits s.1)) := by
  rw [b.orth]
  unfold encode halfBits doubledPair
  simp only [canonical U,map_add]

def evaluations (labels : V →+ T) (target : T →+ T →+ P) : T →+ V :=
  (U.evaluation labels target (1,0,0)).val.prod
    ((U.evaluation labels target (0,1,0)).val.prod
     (U.evaluation labels target (0,0,1)).val)

theorem coordinates (labels : V →+ T) (target : T →+ T →+ P) :
    ∃ ev : T →+ V, (∀ t, target (labels (1,0,0)) t = U.inc (ev t).1) ∧
      (∀ t, target (labels (0,1,0)) t = U.inc (ev t).2.1) ∧
      ∀ t, target (labels (0,0,1)) t = U.inc (ev t).2.2 :=
  ⟨evaluations U labels target,fun t => (U.evaluation_eq _ _ (1,0,0) t).symm,
    fun t => (U.evaluation_eq _ _ (0,1,0) t).symm,fun t => (U.evaluation_eq _ _ (0,0,1) t).symm⟩

#print axioms standard
#print axioms coordinates
end
end Seven.Tower.TopPair
