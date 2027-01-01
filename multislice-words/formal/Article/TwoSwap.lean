import Article.Flip

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B G : Type} [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}

def sw (x : Word I B) (i j : I) : Word I B := x ∘ swap i j

@[simp] theorem sw_left (x : Word I B) (i j) : sw x i j i = x j := by simp [sw]
@[simp] theorem sw_right (x : Word I B) (i j) : sw x i j j = x i := by simp [sw]
theorem sw_out (x : Word I B) {i j k} (a : k≠i) (b : k≠j) : sw x i j k = x k := by
  simp [sw,swap_apply_of_ne_of_ne a b]
theorem sw_reverse (x : Word I B) (i j) : sw x i j = sw x j i := by rw [sw,sw,swap_comm i j]

def Exchange (S : Finset (Word I B)) (f : Word I B → G) (i j : I) :=
  ∀ y∈S, y i≠y j ∧ sw y i j ∈ S ∧ f (sw y i j) = -f y

def Witness (S : Finset (Word I B)) (i j : I) :=
  ∃ x ∈ S, x i≠x j ∧ sw x i j ∈ S

theorem Tail.pair (h : Tail R S f d) {i j} (hi : i∈R) (hj : j∈R)
    (w : Witness S i j) : Exchange S f i j := by
  obtain ⟨C⟩ := h.cube
  obtain ⟨x,hx,n,k⟩ := w
  have ne : i≠j := fun e => n (by rw [e])
  obtain ⟨z,a,rfl⟩ := C.onto _ hx
  obtain ⟨u,b,e⟩ := C.onto _ k
  let L := z ∆ u
  have l : L⊆C.K := stays_in a b
  have flip (y) (hy : y ∈ S) : y i≠y j ∧ C.flip L y = sw y i j := by
    obtain ⟨v,s,rfl⟩ := C.onto _ hy
    have m : C.flip L (C.w v) ∈ S := C.flip_mem l _
    have T (r) : C.flip L (C.w v) r = C.w v r ↔ C.w z r = sw (C.w z) i j r := by
      rw [C.flip_w s,C.translate _ a b s,e]
    have f (r) (p : r≠i) (q : r≠j) : C.w v r = C.flip L (C.w v) r :=
      ((T r).mpr (sw_out _ p q).symm).symm
    have bad : C.w v i ≠ C.flip L (C.w v) i := fun g => n (by
      simpa using (T i).mp g.symm)
    obtain ⟨A,D⟩ := two_exchange hi hj ne (h.fixed _ hy _ m) f bad
    refine ⟨fun q => bad (q.trans D),?_⟩
    funext r
    by_cases p : r=i
    · rw [p,sw_left,D]
    by_cases q : r=j
    · rw [q,sw_right,A]
    rw [sw_out _ p q,f _ p q]
  have sub : L ⊆ {i,j} := by
    intro p hp
    have pK := l hp
    by_contra q
    simp only [mem_insert,mem_singleton,not_or] at q
    have eq := congrFun (flip _ hx).2 p
    rw [sw_out _ q.1 q.2] at eq
    have t := C.varies pK hx p
    have m := C.projection (z:=z ∆ L) (stays_in a l) pK
    rw [C.flip_w a] at eq
    rw [eq,C.projection a pK] at m
    simp only [mem_symmDiff,hp] at m
    tauto
  have diff : ¬ (i ∈ L ∧ j ∈ L) := by
    rintro ⟨g,k'⟩
    have iK := l g
    have jK := l k'
    let y := C.flip {i} (C.w z)
    have sy : y∈S := C.flip_mem (singleton_subset_iff.mpr iK) _
    have yi : y i ≠ C.w z i := (C.varies iK hx i).mpr (by rw [C.projection_form iK];simp)
    have yj : y j = C.w z j := not_ne_iff.mp (mt (C.varies iK hx j).mp (by
      rw [C.projection_form jK];simp [ne]))
    have t := h.third hx sy k i yi (by simpa using Ne.symm n)
    exact (flip _ sy).1 (t.trans ((sw_left _ _ _).trans yj.symm))
  have nL : L.Nonempty := ne_empty_iff_nonempty.mp (by
    intro z0
    have g := Finset.symmDiff_eq_empty.mp z0
    exact n (by simpa using congrFun (g ▸ e : C.w z = sw (C.w z) i j) i))
  obtain ⟨p,hp⟩ := nL
  have one : L={p} := eq_singleton_iff_unique_mem.mpr ⟨hp,fun t ht => by
    have A := sub hp
    have B := sub ht
    simp only [mem_insert,mem_singleton] at A B
    grind⟩
  intro y hy
  obtain ⟨m,n⟩ := flip y hy
  exact ⟨m,n ▸ C.flip_mem l y,by rw [←n,one,C.flip_sign (l hp) hy]⟩

#print axioms Tail.pair
end
end Multislice
