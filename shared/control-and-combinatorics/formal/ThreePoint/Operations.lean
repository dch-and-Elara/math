import ThreePoint.Polynomial

namespace Journal.Packed.Poly

def c (a : ℤ) := term a 0 0 0
def X := term 1 1 0 0
def Y := term 1 0 1 0
def Z := term 1 0 0 1

instance : Add Poly := ⟨plus⟩
instance : Mul Poly := ⟨times⟩
instance : Sub Poly := ⟨fun p q => p + c (-1) * q⟩

def sq (p : Poly) := p * p

def squares : List Poly → Poly
  | [] => c 0
  | p :: ps => sq p + squares ps

def univ : List ℤ → Poly → Poly
  | [], _ => c 0
  | a :: l, x => if l.isEmpty then c a else c a + x * univ l x

def cross : List (List ℤ) → Poly → Poly → Poly
  | [], _, _ => c 0
  | p :: ps, x, y => univ p x * univ p y + cross ps x y

def rotate : Poly → Poly
  | term a i j k => term a k i j
  | plus p q => plus p.rotate q.rotate
  | times p q => times p.rotate q.rotate

def flip : Poly → Poly
  | term a i j k => term a j i k
  | plus p q => plus p.flip q.flip
  | times p q => times p.flip q.flip

def cyclic (p : Poly) := p + rotate p + rotate (rotate p)
def symm (p : Poly) := cyclic p + cyclic (flip p)

@[simp] theorem ev_c (u v w : ℝ) (a : ℤ) : (c a).atPoint u v w = a := by simp [c,atPoint]
@[simp] theorem ev_X (u v w : ℝ) : X.atPoint u v w = u := by simp [X,atPoint]
@[simp] theorem ev_Y (u v w : ℝ) : Y.atPoint u v w = v := by simp [Y,atPoint]
@[simp] theorem ev_Z (u v w : ℝ) : Z.atPoint u v w = w := by simp [Z,atPoint]
@[simp] theorem ev_add (u v w : ℝ) (p q : Poly) :
    (p + q).atPoint u v w = p.atPoint u v w + q.atPoint u v w := rfl
@[simp] theorem ev_mul (u v w : ℝ) (p q : Poly) :
    (p * q).atPoint u v w = p.atPoint u v w * q.atPoint u v w := rfl
@[simp] theorem ev_sub (u v w : ℝ) (p q : Poly) :
    (p - q).atPoint u v w = p.atPoint u v w - q.atPoint u v w := by
  change (p + c (-1) * q).atPoint u v w = _
  simp [sub_eq_add_neg]
@[simp] theorem ev_sq (u v w : ℝ) (p : Poly) :
    p.sq.atPoint u v w = p.atPoint u v w ^ 2 := by simp [sq,pow_two]

theorem squares_nonneg (ps : List Poly) (u v w : ℝ) : 0 ≤ (squares ps).atPoint u v w := by
  induction ps with
  | nil => simp [squares]
  | cons p ps h => rw [squares, ev_add, ev_sq]; exact add_nonneg (sq_nonneg _) h

theorem rotate_at (p : Poly) (u v w : ℝ) : p.rotate.atPoint u v w = p.atPoint v w u := by
  induction p with
  | term => simp only [rotate,atPoint]; ring
  | plus _ _ hp hq => simp only [rotate,atPoint,hp,hq]
  | times _ _ hp hq => simp only [rotate,atPoint,hp,hq]

theorem flip_at (p : Poly) (u v w : ℝ) : p.flip.atPoint u v w = p.atPoint v u w := by
  induction p with
  | term => simp only [flip,atPoint]; ring
  | plus _ _ hp hq => simp only [flip,atPoint,hp,hq]
  | times _ _ hp hq => simp only [flip,atPoint,hp,hq]

theorem symm_at (p : Poly) (u v w : ℝ) :
    p.symm.atPoint u v w = p.atPoint u v w + p.atPoint v w u + p.atPoint w u v +
      (p.atPoint v u w + p.atPoint w v u + p.atPoint u w v) := by
  simp only [symm,cyclic,ev_add,rotate_at,flip_at]

noncomputable def evalUni : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * evalUni l x

noncomputable def evalCross : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: ps, x, y => evalUni p x * evalUni p y + evalCross ps x y

@[simp] theorem univ_at (l : List ℤ) (x : Poly) (u v w : ℝ) :
    (univ l x).atPoint u v w = evalUni l (x.atPoint u v w) := by
  induction l with
  | nil => simp [univ,evalUni]
  | cons a l ih =>
    rw [univ,evalUni]
    split
    · rename_i h
      simp at h
      subst l
      simp [evalUni]
    · simp only [ev_add, ev_c, ev_mul, ih]

@[simp] theorem cross_at (l : List (List ℤ)) (x y : Poly) (u v w : ℝ) :
    (cross l x y).atPoint u v w = evalCross l (x.atPoint u v w) (y.atPoint u v w) := by
  induction l <;> simp_all [cross,evalCross]

end Journal.Packed.Poly
