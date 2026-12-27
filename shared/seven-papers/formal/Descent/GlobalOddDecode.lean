import Descent.GlobalOddUnits

namespace Seven.Descent.Global

open NumberField Seven.Mumford
noncomputable section

variable {a : Side} {p : ℕ} {f : OddFactor} {fs : List OddFactor}

theorem piece_add {L : Type*} [Field L] (u v : Sq L) (m n : ℕ) :
    piece u v (m ^^^ n) = piece u v m * piece u v n := by
  have h (x : Sq L) (d : ℕ) :
      (if ((m ^^^ n) / 2^d) % 2 = 1 then x else 1) =
        (if (m / 2^d) % 2 = 1 then x else 1)*(if (n / 2^d) % 2 = 1 then x else 1) := by
    have he (y : ℕ) : (y / 2^d % 2 = 1) = (y.testBit d = true) := by
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    simp only [he,Nat.testBit_xor]
    cases m.testBit d <;> cases n.testBit d <;> simp [sq_id]
  have h0 := h u 0
  have h1 := h v 1
  simp only [pow_zero,pow_one,Nat.div_one] at h0 h1
  rw [piece,piece,piece,h0,h1,mul_mul_mul_comm]

theorem piece_mod {L : Type*} [Field L] (u v : Sq L) {m n : ℕ} (h : m%4 = n%4) :
    piece u v m = piece u v n := by
  rw [piece,piece,show m%2 = n%2 by omega,show m/2%2 = n/2%2 by omega]

theorem comp_ne (H : OddField a p f) (v : Place a) (hg : v.g = piOf a f) :
    component v f 1 ≠ 1 ∧ component v f 2 ≠ 1 ∧ component v f 3 ≠ 1 := by
  have hn : nrep a f ∉ ideal v.g := by rw [hg]; exact H.nunit
  have hp := (maximal v.prime).isPrime
  have hu : nrep a f ≠ 0 := fun h => hn (by rw [h]; exact Ideal.zero_mem _)
  have h1 : cl (v.embed (v.g : K a)) ≠ 1 := by
    rw [ne_eq,cl_eq,Place.square_int]
    exact Once.not_square v.prime.ne_zero hp ⟨1,(mul_one _).symm,hp.one_notMem⟩
  have h2 : cl (v.embed (nrep a f : K a)) ≠ 1 := by
    rw [ne_eq,cl_eq,Place.square_int,hg]
    exact mt reduce_square H.nonsq
  have h3 : cl (v.embed (v.g : K a))*cl (v.embed (nrep a f : K a)) ≠ 1 := by
    rw [← cl_mul (nz_int v.prime.ne_zero) (nz_int hu),← map_mul,ne_eq,cl_eq]
    change ¬IsSquare (v.embed ((↑(v.g*nrep a f) : K a)))
    rw [Place.square_int]
    exact Once.not_square v.prime.ne_zero hp ⟨_,rfl,hn⟩
  simpa [component,piece] using And.intro h1 (And.intro h2 h3)

theorem comp_kernel (H : OddField a p f) (v : Place a) (hg : v.g = piOf a f)
    {n : ℕ} (h : component v f n = 1) : n%4 = 0 := by
  have he : component v f (n%4) = 1 := (piece_mod _ _ (Nat.mod_mod _ _)).trans h
  obtain ⟨h1,h2,h3⟩ := comp_ne H v hg
  generalize hn : n%4 = t at he ⊢
  have ht : t < 4 := hn ▸ Nat.mod_lt n (by decide)
  interval_cases t <;> trivial

structure OddFrame (a : Side) (p : ℕ) (fs : List OddFactor) where
  good : p ∈ support
  valid : ∀ f ∈ fs, OddField a p f
  slots : Above a p ≃ Fin fs.length
  match_g : ∀ v : Above a p, v.val.g = piOf a fs[slots v]

def oddFrameOf (h : factorsOK a p fs = true) : OddFrame a p fs := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hp,h2,hnd⟩ := of_decide_eq_true hd
  have hv : ∀ f ∈ fs, OddField a p f :=
    fun f hf => oddFactor_sound hp h2 (List.all_eq_true.mp hc f hf)
  let t : Fin fs.length → Above a p := fun i =>
    ⟨⟨piOf a fs[i],((packets a hp).all _ (hv _ (List.getElem_mem _)).above_mem).1⟩,
      (hv _ (List.getElem_mem _)).above_mem⟩
  have hi : Function.Injective t := by
    intro i j hij
    have he := congrArg (fun v : Above a p => (v.val.g : K a)) hij
    let gs := (fs.map (piOf a)).map (fun x : O a => (x : K a))
    have eq : gs.length = fs.length := by simp [gs]
    have hget (i : Fin fs.length) : gs.get ((finCongr eq.symm) i) = ((t i).val.g : K a) := by
      simp [gs,t]
    exact (finCongr eq.symm).injective ((List.nodup_iff_injective_get.mp hnd)
      ((hget i).trans (he.trans (hget j).symm)))
  have hs : Function.Surjective t := by
    intro v
    have hm := of_decide_eq_true (List.all_eq_true.mp hb _ v.property)
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
    refine ⟨⟨i,hi⟩,Subtype.ext ?_⟩
    have eq : (t ⟨i,hi⟩).val.g = v.val.g := RingOfIntegers.ext he
    exact (show ∀ x y : Place a, x.g = y.g → x = y by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ heq; simp only at heq; subst y; rfl) _ _ eq
  let e := Equiv.ofBijective t ⟨hi,hs⟩
  exact ⟨hp,hv,e.symm,fun v => congrArg (fun x : Above a p => x.val.g) (e.apply_symm_apply v).symm⟩

theorem blocks_zero {n k : ℕ} (hn : n < 2^(2*k))
    (h : ∀ i : Fin k, (n >>> (2*i.val))%4 = 0) : n = 0 := by
  induction k generalizing n with
  | zero => simpa using hn
  | succ k ih =>
    have h0 := h 0
    simp at h0
    have h1 : n >>> 2 = 0 := by
      apply ih
      · rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
        rwa [← pow_add,← Nat.mul_succ]
      intro i
      rw [← Nat.shiftRight_add,Nat.add_comm,← Nat.mul_succ]
      exact h i.succ
    rw [Nat.shiftRight_eq_div_pow] at h1
    norm_num at h1
    omega

namespace OddFrame
variable (d : OddFrame a (p+1) fs)
def decode (n : ℕ) : Fibre a (p+1) := fun v : Above a (p+1) =>
  component v.val fs[d.slots v] (n >>> (2*(d.slots v).val))

theorem zero : d.decode 0 = 1 := by
  funext v
  change component _ _ (0 >>> _) = (1 : Sq v.val.L)
  simp [component,piece]

theorem add (x y : ℕ) : d.decode (x ^^^ y) = d.decode x * d.decode y := by
  funext v
  change component v.val fs[d.slots v] ((x ^^^ y) >>> (2*(d.slots v).val)) = _ * _
  rw [quotient_xor]
  exact piece_add _ _ _ _

theorem inj : Set.InjOn d.decode {n | n < 2^(2*fs.length)} := by
  intro x hx y hy he
  have hz : d.decode (x ^^^ y) = 1 := by
    rw [d.add,he]
    funext v
    exact sq_id _
  have eq : x ^^^ y = 0 := by
    apply blocks_zero (Nat.xor_lt_two_pow (n := 2*fs.length) hx hy)
    intro i
    obtain ⟨v,rfl⟩ := d.slots.surjective i
    exact comp_kernel (d.valid _ (List.getElem_mem _)) v.val (d.match_g v)
      (congrFun hz v)
  exact xor_injective x (by simpa using eq : x ^^^ y = x ^^^ x) |>.symm

end OddFrame

end
end Seven.Descent.Global
