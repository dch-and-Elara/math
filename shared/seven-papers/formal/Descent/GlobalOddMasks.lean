import Descent.GlobalOddDecode

namespace Seven.Descent.Global

open NumberField Seven.Mumford
noncomputable section

variable {a : Side} {p : ℕ} {fs : List OddFactor}

theorem oddProduct_sound {fs₀ : List OddFactor} (hp : p ∈ support)
    (hv : ∀ f ∈ fs, OddField a p f) (q : QPoly) (ts : List OddValue) (m : ℕ)
    (hc : (fs.zip ts).all (fun (f,t) => checkedValue a p f q t) = true)
    (hm : oddProductMask ⟨a,p,fs₀⟩ q fs ts = some m) :
    m < 2^(2*fs.length) ∧ ∀ i : Fin fs.length, ∀ v : Place a, v.g = piOf a fs[i] →
      cl (v.embed (QPoly.eval (root a) q)) =
      component v fs[i] (m >>> (2*i.val)) := by
  induction fs generalizing ts m with
  | nil =>
    cases ts <;> simp [oddProductMask] at hm
    subst m
    exact ⟨by decide,fun i => Fin.elim0 i⟩
  | cons f fs ih =>
    cases ts with
    | nil => simp [oddProductMask] at hm
    | cons t ts =>
      cases h1 : t.getMask ⟨a,p,fs₀⟩ f q with
      | none => simp [oddProductMask,h1] at hm
      | some b =>
        cases h2 : oddProductMask ⟨a,p,fs₀⟩ q fs ts with
        | none => simp [oddProductMask,h1,h2] at hm
        | some bs =>
          simp [oddProductMask,h1,h2] at hm
          subst m
          simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at hc
          obtain ⟨hb,he⟩ := ih (fun x h => hv x (by simp [h])) ts bs hc.2 h2
          obtain ⟨e,u,_,_,hm⟩ := OddValue.normalized (z := root a) (root_eq a) h1
          have hlt : b < 4 := by cases h : t.bit <;> simp [h] at hm <;> omega
          constructor
          · rw [List.length_cons,Nat.mul_succ,pow_add]
            norm_num
            omega
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · intro v hg
            simp only [Fin.val_zero,Nat.mul_zero,Nat.shiftRight_zero] at hg ⊢
            exact (odd_value hp (hv f (by simp)) v hg q t b h1 hc.1).trans
              (piece_mod _ _ (by omega))
          · intro v hg
            simp only [Fin.val_succ] at hg ⊢
            rw [Nat.mul_succ,Nat.add_comm (2*j.val),Nat.shiftRight_add,
              show (b+4*bs) >>> 2 = bs by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega]
            exact he j v hg

def atPlace (a : Side) (p : ℕ) (q : QPoly) :=
  localize a p (cl (QPoly.eval (root a) q))

theorem OddFrame.masks (d : OddFrame a (p+1) fs) (qs : List QPoly)
    (ts : List (List OddValue)) (ms : List ℕ)
    (hc : checks a (p+1) fs qs ts = true) (hm : oddMasks ⟨a,p+1,fs⟩ qs ts = some ms) :
    (∀ n ∈ ms, n < 2^(2*fs.length)) ∧ qs.map (atPlace a (p+1)) = ms.map d.decode := by
  induction qs generalizing ts ms with
  | nil =>
    cases ts <;> simp [oddMasks] at hm
    subst ms
    simp
  | cons q qs ih =>
    cases ts with
    | nil => simp [oddMasks] at hm
    | cons t ts =>
      cases h1 : oddProductMask ⟨a,p+1,fs⟩ q fs t with
      | none => simp [oddMasks,h1] at hm
      | some b =>
        cases h2 : oddMasks ⟨a,p+1,fs⟩ qs ts with
        | none => simp [oddMasks,h1,h2] at hm
        | some bs =>
          simp [oddMasks,h1,h2] at hm
          subst ms
          simp only [checks,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at hc
          obtain ⟨hbs,hes⟩ := ih ts bs hc.2 h2
          obtain ⟨hb,he⟩ := oddProduct_sound d.good d.valid q t b hc.1 h1
          constructor
          · exact List.forall_mem_cons.mpr ⟨hb,hbs⟩
          rw [List.map_cons,List.map_cons,hes]
          congr 1
          funext v
          exact (localize_finite _ v).trans (he (d.slots v) v.val (d.match_g v))

#print axioms OddFrame.masks
#print axioms OddFrame.inj

end
end Seven.Descent.Global
