import Network.AlignLimit

noncomputable section
namespace Network.Align
open Filter Finset
open scoped _root_.Topology Classical

structure Widths where
  atN : ℕ → Type
  fin : ∀ n, Fintype (atN n)
attribute [instance] Widths.fin
def Widths.sub (X : Widths) (j : ℕ → ℕ) : Widths := ⟨fun n => X.atN (j n),fun _ => X.fin _⟩
def population {I : Type} [Fintype I] (p : I → Prop) := size {i // p i}

structure Sequence {V : Type} (S : SideGraph V) (α : V → ℝ) (β : ℝ) where
  X : Widths
  Y : Widths
  g : ∀ n, X.atN n → V
  c : ∀ n, Code S (g n) (Y.atN n)
  K : ℝ
  s : ℕ → ℝ
  gain : ∀ n, Gain (c n) K
  nonneg : 0 ≤ K
  pos : ∀ n, 0 < s n
  inputs : ∀ n, 0 < size (X.atN n)
  grow : Tendsto s atTop atTop
  source : ∀ v, Tendsto (fun n => population (fun i => g n i = v) / s n) atTop (𝓝 (α v))
  wire : Tendsto (fun n => size (Y.atN n) / s n) atTop (𝓝 β)
  robust : Tendsto (fun n => mse (c n)) atTop (𝓝 0)

variable {V : Type} {S : SideGraph V} {α : V → ℝ} {β : ℝ}
def Sequence.sub (r : Sequence S α β) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) :
    Sequence S α β where
  X := r.X.sub j
  Y := r.Y.sub j
  g n := r.g (j n)
  c n := r.c (j n)
  K := r.K
  s n := r.s (j n)
  gain n := r.gain (j n)
  nonneg := r.nonneg
  pos n := r.pos (j n)
  inputs n := r.inputs (j n)
  grow := r.grow.comp hj
  source v := (r.source v).comp hj
  wire := r.wire.comp hj
  robust := r.robust.comp hj

structure Prepared (r : Sequence S α β) where
  W : ℝ
  ε : ℕ → ℝ
  limit : Tendsto ε atTop (𝓝 0)
  p : ∀ n, Frame (r.c n) (r.s n) W (ε n)
  f : ∀ n, Normalized (p n)

theorem total [Fintype V] (r : Sequence S α β) :
    Tendsto (fun n => size (r.X.atN n)/r.s n) atTop (𝓝 (∑ v, α v)) := by
  have he (n) : size (r.X.atN n) = ∑ v, population (fun i => r.g n i = v) := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (r.g n))
    rw [Fintype.card_sigma] at h
    unfold population size
    exact_mod_cast h.symm
  simp_rw [he,sum_div]
  exact tendsto_finsetSum _ (fun i _ => r.source i)

theorem prepare_subsequence [Fintype V] (G : Chaos) (H : SVD) (r : Sequence S α β) :
    ∃ j : ℕ → ℕ, ∃ hj : Tendsto j atTop atTop, Nonempty (Prepared (r.sub j hj)) := by
  let C := max (∑ v, α v) β + 1
  have hi := (total r).eventually (gt_mem_nhds (show (∑ v, α v) < C by
    unfold C; linarith [le_max_left (∑ v, α v) β]))
  have hb := r.wire.eventually (gt_mem_nhds (show β < C by
    unfold C; linarith [le_max_right (∑ v, α v) β]))
  let W := budget C r.K
  have find (m : ℕ) : ∃ n, m ≤ n ∧ Nonempty (Frame (r.c n) (r.s n) W (W / (m+1:ℕ))) := by
    have hm : 0 < m+1 := Nat.succ_pos m
    have ht := step_pos (m+1)
    have he := r.robust.eventually
      (gt_mem_nhds (show 0 < step (m+1)^2 / ((m+1:ℕ):ℝ) by positivity))
    obtain ⟨n,hn,hi',hb',he'⟩ := ((eventually_ge_atTop m).and (hi.and (hb.and he))).exists
    exact ⟨n,hn,point _ G r.nonneg (r.gain n) (r.pos n) (r.inputs n)
      ((div_lt_iff₀ (r.pos n)).mp hi').le ((div_lt_iff₀ (r.pos n)).mp hb').le hm he'.le⟩
  choose j hj hf using find
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let p (n) := (hf n).some
  refine ⟨j,ht,⟨⟨W,fun n => W / ((n+1:ℕ):ℝ),?_,p,fun n => (normalize H (p n)).some⟩⟩⟩
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem prepare [Fintype V] (G : Chaos) (H : SVD) (r : Sequence S α β) :
    ∃ r' : Sequence S α β, Nonempty (Prepared r') := by
  obtain ⟨j,hj,h⟩ := prepare_subsequence G H r
  exact ⟨_,h⟩

#print axioms prepare_subsequence
#print axioms prepare
end Network.Align