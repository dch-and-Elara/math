import ThreePoint.Packing

namespace Journal.ThreePoint
open Journal.Packed Journal.Packed.Poly

def pForm (a b d e : ℤ) (x : Poly) :=
  c a * (c 2 * x) +
  c b * (c 4 * sq x - c 1) +
  c d * (c 8 * sq x * x - c 4 * x) +
  c e * (c 16 * sq (sq x) - c 12 * sq x + c 1)

def bForm (l₀ l₁ l₂ l₃ l₄ : List (List ℤ)) (x y z : Poly) :=
  let t := z - x * y
  let r := (c 1 - sq x) * (c 1 - sq y)
  c 6912 * cross l₀ x y +
  c 6912 * cross l₁ x y * t +
  c 3456 * cross l₂ x y * (c 3 * sq t - r) +
  c 3456 * cross l₃ x y * (c 5 * sq t * t - c 3 * r * t) +
  c 864 * cross l₄ x y * (c 35 * sq (sq t) - c 30 * r * sq t + c 3 * sq r)

def guardFactor (x : Poly) := (c 1 + x) * (c 1 - c 2 * x)

def detForm := c 1 + c 2 * X * Y * Z - sq X - sq Y - sq Z

def pairSq (l₀ l₁ : List Poly) :=
  c 6912 * (squares l₀ + guardFactor X * squares l₁)

def triSq (l₀ l₁ l₂ l₃ l₄ : List Poly) :=
  let a := guardFactor X
  let b := guardFactor Y
  let d := guardFactor Z
  c 192 * (squares l₀ + (a+b+d) * squares l₁ +
    (a*b + b*d + a*d) * squares l₂ + a*b*d * squares l₃ + detForm * squares l₄)

def pairTest (p b s : Poly) (p₁ shift : ℤ) (margin : ℕ) :=
  b + p + c p₁ + c (23 * shift) + s + c margin

def triTest (b s : Poly) (shift : ℤ) (margin : ℕ) :=
  (b + s).symm - c (6 * shift) + c margin

end Journal.ThreePoint
