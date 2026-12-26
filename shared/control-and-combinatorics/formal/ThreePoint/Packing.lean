import ThreePoint.Operations
import PackedSum.Zero

namespace Journal.Packed.Poly

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Exact polynomial evaluation via base substitution with a no-carry bound. -/
theorem pack_sound (p : Poly) (B : ℤ) (hB : 1 < B)
    (hd : p.degree ≤ 14) (hn : (p.weight : ℤ) < B) (hz : p.pack B = 0) (u v w : ℝ) :
    p.atPoint u v w = 0 := by
  obtain ⟨I,fi,a,i,j,k,he,ha,hb,hv⟩ := p.expand B u v w
  let f (n : ℕ) := u^(n%15) * v^(n/15%15) * w^(n/225)
  have hf (t : I) : f (key (i t) (j t) (k t)) = u^i t * v^j t * w^k t := by
    have ht := (he t).trans hd
    unfold f key
    congr 2 <;> congr 1 <;> omega
  rw [← hv]
  simpa only [hf] using eval_zero a (fun t => key (i t) (j t) (k t)) f B hB (ha.trans_lt hn) (hb.trans hz)

/-- No external arithmetic is trusted. All three fields can be checked by kernel reduction. -/
def base : ℤ := 2 ^ 128

def ok (p : Poly) : Bool :=
  decide (p.degree ≤ 14) && decide (p.weight < 2^128) && decide (p.pack base = 0)

theorem ok_sound (p : Poly) (h : ok p = true) (u v w : ℝ) : p.atPoint u v w = 0 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  apply pack_sound p base (by unfold base; norm_num) h.1.1 _ h.2
  unfold base
  exact_mod_cast h.1.2

def certificate (p err : Poly) (margin : ℕ) : Bool :=
  ok (p - err) && decide (err.weight < margin)

theorem certificate_sound (p err : Poly) (margin : ℕ) (h : certificate p err margin = true)
    {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    p.atPoint u v w < (margin : ℝ) := by
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := ok_sound _ h.1 u v w
  rw [ev_sub,sub_eq_zero] at he
  rw [he]
  exact (le_abs_self _).trans_lt ((err.bound hu hv hw).trans_lt (by exact_mod_cast h.2))

#print axioms certificate_sound
end Journal.Packed.Poly
