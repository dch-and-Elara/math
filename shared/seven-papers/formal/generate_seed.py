import json, sympy as s, pathlib, math
from pathlib import Path as P
inputs=json.loads(P(__file__).resolve().parent.joinpath('Inputs','pairings.json').read_text(encoding='utf8'))
m=s.Symbol('m')
out=['''import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Integer numerators and common denominators of the two pairing scalars.
The witnesses are the rational input data from pairings.json. -/
namespace Seven.Tower.Seed
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def octic (x : ℤ) : ℤ := 149361408*x^8 + 11711831040*x^7 - 295798809600*x^6 +
  2920565088000*x^5 + 2359532100000*x^4 - 16515100200000*x^3 -
  9458561000000*x^2 - 2117716250000*x + 152719921875

def slope (x : ℤ) : ℤ := 8*149361408*x^7 + 7*11711831040*x^6 - 6*295798809600*x^5 +
  5*2920565088000*x^4 + 4*2359532100000*x^3 - 3*16515100200000*x^2 -
  2*9458561000000*x - 2117716250000
''']
for k,v in [('positive_C','C'),('negative_L','L')]:
 den,poly=s.Poly(s.sympify(inputs[k]),m).clear_denoms()
 out.append(f'def den{v} : ℤ := {den}\ndef num{v} (x : ℤ) : ℤ :=\n  '+' +\n  '.join(f'({z})*x^{7-i}' for i,z in enumerate(poly.all_coeffs()))+'\n')
out.append('''def Value (p x v : ℤ) (num : ℤ → ℤ) (den : ℤ) : Prop :=
  den % p ≠ 0 ∧ (num x - v * den) % p = 0

theorem seed85121 : Nat.Prime 85121 ∧ 85121 % 8 = 1 ∧
    octic 48048 % 85121 = 0 ∧ slope 48048 % 85121 = 45562 ∧
    Value 85121 48048 32170 numC denC ∧ Value 85121 48048 68256 numL denL := by
  refine ⟨by norm_num, ?_⟩
  unfold Value
  decide +kernel

theorem seed3617 : Nat.Prime 3617 ∧ 3617 % 8 = 1 ∧
    octic 1100 % 3617 = 0 ∧ slope 1100 % 3617 = 1592 ∧
    Value 3617 1100 1497 numC denC ∧ octic 2289 % 3617 = 0 ∧
    slope 2289 % 3617 = 455 ∧ Value 3617 2289 1474 numC denC := by
  refine ⟨by norm_num, ?_⟩
  unfold Value
  decide +kernel

private theorem evenStep {p : ℕ} (x a b : ZMod p) (n : ℕ)
    (h : x ^ n = a) (hs : a * a = b) : x ^ (n * 2) = b := by
  rw [pow_mul, h, sq, hs]

private theorem oddStep {p : ℕ} (x a b : ZMod p) (n : ℕ)
    (h : x ^ n = a) (hs : a * a * x = b) : x ^ (n * 2 + 1) = b := by
  rw [pow_succ, pow_mul, h, sq, hs]
''')
def emit(p,x):
 n=p//2
 out.append(f'theorem nonsquare_{p}_{x} : ¬IsSquare ({x} : ZMod {p}) := by')
 out.append(f'  let _ : Fact (Nat.Prime {p}) := ⟨seed{p}.1⟩')
 out.append(f'  rw [ZMod.euler_criterion {p} (by decide)]')
 out.append(f'  have h1 : ({x} : ZMod {p}) ^ 1 = {x} := pow_one _')
 a=1
 for bit in bin(n)[3:]:
  b=a*2+int(bit)
  out.append(f'  have h{b} : ({x} : ZMod {p}) ^ {b} = {pow(x,b,p)} := '+('odd' if bit=='1' else 'even')+f'Step _ _ _ {a} h{a} (by decide)')
  a=b
 out.append(f'  change ({x} : ZMod {p}) ^ {a} ≠ 1\n  rw [h{a}]\n  decide\n')
for p,x in [(85121,32170),(85121,68256),(3617,1497),(3617,1474)]:emit(p,x)
out.append('''theorem simultaneous :
    ∃ x : ℤ, octic x % 85121 = 0 ∧ slope x % 85121 ≠ 0 ∧
      Value 85121 x 32170 numC denC ∧ ¬IsSquare (32170 : ZMod 85121) ∧
      Value 85121 x 68256 numL denL ∧ ¬IsSquare (68256 : ZMod 85121) := by
  obtain ⟨_,_,h,h',hc,hl⟩ := seed85121
  exact ⟨48048,h,by rw [h']; decide,hc,nonsquare_85121_32170,hl,nonsquare_85121_68256⟩

#print axioms simultaneous
#print axioms seed3617
#print axioms nonsquare_3617_1497
#print axioms nonsquare_3617_1474
end Seven.Tower.Seed''')
import argparse
cli=argparse.ArgumentParser()
cli.add_argument('--check',action='store_true')
p=P(__file__).resolve().parent/'Tower'/'Seed.lean'
s='\n'.join(out)+'\n'
if cli.parse_args().check:
    if s!=p.read_text(encoding='utf8'): raise ValueError('witness mismatch')
    print('seed matches rational pairing data')
else:p.write_bytes(s.encode('utf8'))
