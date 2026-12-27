import Mathlib.NumberTheory.LegendreSymbol.Basic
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

def denC : ℤ := 2721227718584101928399115215261435384374781498089729687500000000
def numC (x : ℤ) : ℤ :=
  (-107014797961808339002522708330115336429097463630758924575616)*x^7 +
  (-8358611952344264192037379768114386471263666778834361247757120)*x^6 +
  (214493300256472820373144716102404190465913054105766890575546400)*x^5 +
  (-2157782708891591258109678131876767441200620788375707560133810000)*x^4 +
  (-1039962411814133071320554485958550806000807344994303626603725000)*x^3 +
  (12249522661625523561389314060078798823313284370862530765576712500)*x^2 +
  (2916303854100843019632817978590155735721929513655381897612218750)*x^1 +
  (-205593836625778861257790681805353386439521333325873090158046875)*x^0

def denL : ℤ := 19830322265625
def numL (x : ℤ) : ℤ :=
  (-8180617517678592)*x^7 +
  (-641647614461091840)*x^6 +
  (16187391348832972800)*x^5 +
  (-159541697880472320000)*x^4 +
  (-133929807776995200000)*x^3 +
  (907638430906996800000)*x^2 +
  (568909785608116000000)*x^1 +
  (151670328681430000000)*x^0

def Value (p x v : ℤ) (num : ℤ → ℤ) (den : ℤ) : Prop :=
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

theorem nonsquare_85121_32170 : ¬IsSquare (32170 : ZMod 85121) := by
  let _ : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
  rw [ZMod.euler_criterion 85121 (by decide)]
  have h1 : (32170 : ZMod 85121) ^ 1 = 32170 := pow_one _
  have h2 : (32170 : ZMod 85121) ^ 2 = 7782 := evenStep _ _ _ 1 h1 (by decide)
  have h5 : (32170 : ZMod 85121) ^ 5 = 64623 := oddStep _ _ _ 2 h2 (by decide)
  have h10 : (32170 : ZMod 85121) ^ 10 = 10748 := evenStep _ _ _ 5 h5 (by decide)
  have h20 : (32170 : ZMod 85121) ^ 20 = 10307 := evenStep _ _ _ 10 h10 (by decide)
  have h41 : (32170 : ZMod 85121) ^ 41 = 74866 := oddStep _ _ _ 20 h20 (by decide)
  have h83 : (32170 : ZMod 85121) ^ 83 = 24160 := oddStep _ _ _ 41 h41 (by decide)
  have h166 : (32170 : ZMod 85121) ^ 166 = 30903 := evenStep _ _ _ 83 h83 (by decide)
  have h332 : (32170 : ZMod 85121) ^ 332 = 22910 := evenStep _ _ _ 166 h166 (by decide)
  have h665 : (32170 : ZMod 85121) ^ 665 = 41040 := oddStep _ _ _ 332 h332 (by decide)
  have h1330 : (32170 : ZMod 85121) ^ 1330 = 77494 := evenStep _ _ _ 665 h665 (by decide)
  have h2660 : (32170 : ZMod 85121) ^ 2660 = 33486 := evenStep _ _ _ 1330 h1330 (by decide)
  have h5320 : (32170 : ZMod 85121) ^ 5320 = 13263 := evenStep _ _ _ 2660 h2660 (by decide)
  have h10640 : (32170 : ZMod 85121) ^ 10640 = 47183 := evenStep _ _ _ 5320 h5320 (by decide)
  have h21280 : (32170 : ZMod 85121) ^ 21280 = 65976 := evenStep _ _ _ 10640 h10640 (by decide)
  have h42560 : (32170 : ZMod 85121) ^ 42560 = 85120 := evenStep _ _ _ 21280 h21280 (by decide)
  change (32170 : ZMod 85121) ^ 42560 ≠ 1
  rw [h42560]
  decide

theorem nonsquare_85121_68256 : ¬IsSquare (68256 : ZMod 85121) := by
  let _ : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
  rw [ZMod.euler_criterion 85121 (by decide)]
  have h1 : (68256 : ZMod 85121) ^ 1 = 68256 := pow_one _
  have h2 : (68256 : ZMod 85121) ^ 2 = 38964 := evenStep _ _ _ 1 h1 (by decide)
  have h5 : (68256 : ZMod 85121) ^ 5 = 42975 := oddStep _ _ _ 2 h2 (by decide)
  have h10 : (68256 : ZMod 85121) ^ 10 = 65409 := evenStep _ _ _ 5 h5 (by decide)
  have h20 : (68256 : ZMod 85121) ^ 20 = 70700 := evenStep _ _ _ 10 h10 (by decide)
  have h41 : (68256 : ZMod 85121) ^ 41 = 66151 := oddStep _ _ _ 20 h20 (by decide)
  have h83 : (68256 : ZMod 85121) ^ 83 = 17440 := oddStep _ _ _ 41 h41 (by decide)
  have h166 : (68256 : ZMod 85121) ^ 166 = 16267 := evenStep _ _ _ 83 h83 (by decide)
  have h332 : (68256 : ZMod 85121) ^ 332 = 59221 := evenStep _ _ _ 166 h166 (by decide)
  have h665 : (68256 : ZMod 85121) ^ 665 = 60279 := oddStep _ _ _ 332 h332 (by decide)
  have h1330 : (68256 : ZMod 85121) ^ 1330 = 82835 := evenStep _ _ _ 665 h665 (by decide)
  have h2660 : (68256 : ZMod 85121) ^ 2660 = 33415 := evenStep _ _ _ 1330 h1330 (by decide)
  have h5320 : (68256 : ZMod 85121) ^ 5320 = 30068 := evenStep _ _ _ 2660 h2660 (by decide)
  have h10640 : (68256 : ZMod 85121) ^ 10640 = 14483 := evenStep _ _ _ 5320 h5320 (by decide)
  have h21280 : (68256 : ZMod 85121) ^ 21280 = 19145 := evenStep _ _ _ 10640 h10640 (by decide)
  have h42560 : (68256 : ZMod 85121) ^ 42560 = 85120 := evenStep _ _ _ 21280 h21280 (by decide)
  change (68256 : ZMod 85121) ^ 42560 ≠ 1
  rw [h42560]
  decide

theorem nonsquare_3617_1497 : ¬IsSquare (1497 : ZMod 3617) := by
  let _ : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩
  rw [ZMod.euler_criterion 3617 (by decide)]
  have h1 : (1497 : ZMod 3617) ^ 1 = 1497 := pow_one _
  have h3 : (1497 : ZMod 3617) ^ 3 = 1271 := oddStep _ _ _ 1 h1 (by decide)
  have h7 : (1497 : ZMod 3617) ^ 7 = 3445 := oddStep _ _ _ 3 h3 (by decide)
  have h14 : (1497 : ZMod 3617) ^ 14 = 648 := evenStep _ _ _ 7 h7 (by decide)
  have h28 : (1497 : ZMod 3617) ^ 28 = 332 := evenStep _ _ _ 14 h14 (by decide)
  have h56 : (1497 : ZMod 3617) ^ 56 = 1714 := evenStep _ _ _ 28 h28 (by decide)
  have h113 : (1497 : ZMod 3617) ^ 113 = 2865 := oddStep _ _ _ 56 h56 (by decide)
  have h226 : (1497 : ZMod 3617) ^ 226 = 1252 := evenStep _ _ _ 113 h113 (by decide)
  have h452 : (1497 : ZMod 3617) ^ 452 = 1343 := evenStep _ _ _ 226 h226 (by decide)
  have h904 : (1497 : ZMod 3617) ^ 904 = 2383 := evenStep _ _ _ 452 h452 (by decide)
  have h1808 : (1497 : ZMod 3617) ^ 1808 = 3616 := evenStep _ _ _ 904 h904 (by decide)
  change (1497 : ZMod 3617) ^ 1808 ≠ 1
  rw [h1808]
  decide

theorem nonsquare_3617_1474 : ¬IsSquare (1474 : ZMod 3617) := by
  let _ : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩
  rw [ZMod.euler_criterion 3617 (by decide)]
  have h1 : (1474 : ZMod 3617) ^ 1 = 1474 := pow_one _
  have h3 : (1474 : ZMod 3617) ^ 3 = 71 := oddStep _ _ _ 1 h1 (by decide)
  have h7 : (1474 : ZMod 3617) ^ 7 = 1116 := oddStep _ _ _ 3 h3 (by decide)
  have h14 : (1474 : ZMod 3617) ^ 14 = 1208 := evenStep _ _ _ 7 h7 (by decide)
  have h28 : (1474 : ZMod 3617) ^ 28 = 1613 := evenStep _ _ _ 14 h14 (by decide)
  have h56 : (1474 : ZMod 3617) ^ 56 = 1146 := evenStep _ _ _ 28 h28 (by decide)
  have h113 : (1474 : ZMod 3617) ^ 113 = 2150 := oddStep _ _ _ 56 h56 (by decide)
  have h226 : (1474 : ZMod 3617) ^ 226 = 3591 := evenStep _ _ _ 113 h113 (by decide)
  have h452 : (1474 : ZMod 3617) ^ 452 = 676 := evenStep _ _ _ 226 h226 (by decide)
  have h904 : (1474 : ZMod 3617) ^ 904 = 1234 := evenStep _ _ _ 452 h452 (by decide)
  have h1808 : (1474 : ZMod 3617) ^ 1808 = 3616 := evenStep _ _ _ 904 h904 (by decide)
  change (1474 : ZMod 3617) ^ 1808 ≠ 1
  rw [h1808]
  decide

theorem simultaneous :
    ∃ x : ℤ, octic x % 85121 = 0 ∧ slope x % 85121 ≠ 0 ∧
      Value 85121 x 32170 numC denC ∧ ¬IsSquare (32170 : ZMod 85121) ∧
      Value 85121 x 68256 numL denL ∧ ¬IsSquare (68256 : ZMod 85121) := by
  obtain ⟨_,_,h,h',hc,hl⟩ := seed85121
  exact ⟨48048,h,by rw [h']; decide,hc,nonsquare_85121_32170,hl,nonsquare_85121_68256⟩

#print axioms simultaneous
#print axioms seed3617
#print axioms nonsquare_3617_1497
#print axioms nonsquare_3617_1474
end Seven.Tower.Seed
