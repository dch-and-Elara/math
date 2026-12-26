import Gaussian.CrossoverIntegral

namespace Journal.QuantumOrder
open Journal.Gaussian
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def beforeMass (p : ι → ℝ) (i : ι) : ℝ := ∑ j with j < i, p j

def step (p : ι → ℝ) (f : ℝ → ℝ) (i : ι) : ℝ :=
  f (beforeMass p i + p i) - f (beforeMass p i)

def Initial (S : Finset ι) : Prop := ∀ i ∈ S, ∀ j, j < i → j ∈ S

theorem initial_cut {a : ι} {S : Finset ι} (ha : ∀ j ∈ S, j < a)
    (hi : Initial (insert a S)) : Initial S ∧ (Finset.univ.filter (· < a)) = S := by
  have he : (Finset.univ.filter (· < a)) = S := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Finset.mem_insert.mp (hi a (Finset.mem_insert_self _ _) j h)).resolve_left h.ne,
      ha j⟩
  refine ⟨?_, he⟩
  rw [← he]
  intro i h j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans (Finset.mem_filter.mp h).2⟩

theorem initial_sum (p : ι → ℝ) {f : ℝ → ℝ} (hf : f 0 = 0)
    (S : Finset ι) (hi : Initial S) : ∑ i ∈ S, step p f i = f (∑ i ∈ S, p i) := by
  induction S using Finset.induction_on_max with
  | empty => simp [hf]
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    obtain ⟨hs,he⟩ := initial_cut ha hi
    rw [Finset.sum_insert hn, Finset.sum_insert hn, ih hs,step,beforeMass,he,sub_add_cancel,add_comm]

/-- The coefficients of the ordered increments are nonincreasing.
A bound on all initial segments is therefore a bound on the weighted sum. -/
theorem weighted_initial (g : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ S : Finset ι, Initial S → ∑ i ∈ S, g i ≤ C)
    (S : Finset ι) (hi : Initial S) (b : ι → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hpos : ∀ i ∈ S, 0 ≤ b i) (hmax : ∀ i ∈ S, b i ≤ w)
    (hanti : Antitone b) : ∑ i ∈ S, b i * g i ≤ w * C := by
  induction S using Finset.induction_on_max generalizing b w with
  | empty => simpa only [Finset.sum_empty] using mul_nonneg hw hc
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have hb := hpos a (Finset.mem_insert_self _ _)
    have hb' := hmax a (Finset.mem_insert_self _ _)
    have hu := ih (initial_cut ha hi).1 (fun i => b i - b a) (w - b a) (sub_nonneg.mpr hb')
      (fun i hh => sub_nonneg.mpr (hanti (ha i hh).le))
      (fun i hh => sub_le_sub (hmax i (Finset.mem_insert_of_mem hh)) le_rfl)
      (fun i j hij => sub_le_sub (hanti hij) le_rfl)
    have hv := mul_le_mul_of_nonneg_left (h _ hi) hb
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at hu
    rw [Finset.sum_insert hn] at hv ⊢
    linarith only [hu,hv]

def charge (x y H m : ℝ) : ℝ := H^2 * overlapFactor x (m*y)

theorem charge_zero (x y H : ℝ) : charge x y H 0 = 0 := by
  simp [charge,overlapFactor]

theorem charge_diff {x y m p : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hm : 0 ≤ m) (hp : 0 ≤ p) (H : ℝ) :
    charge x y H (m+p) - charge x y H m =
      H^2*x^2*p*y / ((x + m*y)*(x + (m+p)*y)) := by
  unfold charge overlapFactor
  have h1 : 0 < x + m*y := by positivity
  have h2 : 0 < x + (m+p)*y := by positivity
  field_simp
  ring

theorem charge_diminishing {x y m n p : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hn : m ≤ n) (hp : 0 ≤ p) (H : ℝ) :
    charge x y H (n+p) - charge x y H n ≤ charge x y H (m+p) - charge x y H m := by
  rw [charge_diff hx hy (hm.trans hn) hp, charge_diff hx hy hm hp]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hn0 := hm.trans hn
  gcongr

theorem step_sum_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (H : ℝ) (S : Finset ι) :
    ∑ i ∈ S, step p (charge x y H) i ≤ charge x y H (∑ i ∈ S, p i) := by
  induction S using Finset.induction_on_max with
  | empty => simp [charge_zero]
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have hu : ∑ i ∈ S, p i ≤ beforeMass p a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha i hi⟩) (fun i _ _ => hp i)
    have h1 := charge_diminishing hx hy (Finset.sum_nonneg (fun i _ => hp i)) hu (hp a) H
    rw [Finset.sum_insert hn,Finset.sum_insert hn,add_comm (p a),step]
    linarith only [h1,ih]

theorem charge_le_loss {x y m : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hm : 0 ≤ m) (H v : ℝ) :
    charge x y H m ≤ x*v^2 + m*y*(v-H)^2 := by
  unfold charge overlapFactor
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < x+m*y)]
  nlinarith only [sq_nonneg (x*v + m*y*(v-H))]

theorem deficit_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (H v : ℝ) :
    ∑ i, max (step p (charge x y H) i - p i*y*(v-H)^2) 0 ≤ x*v^2 := by
  let f i := step p (charge x y H) i - p i*y*(v-H)^2
  let S := Finset.univ.filter (fun i => 0 ≤ f i)
  have hh : ∑ i, max (f i) 0 = ∑ i ∈ S, f i := by
    unfold S
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by split <;> [exact max_eq_left (by assumption); exact max_eq_right (le_of_not_ge (by assumption))])
  change ∑ i, max (f i) 0 ≤ _
  rw [hh]
  simp only [f,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith only [step_sum_le p hp hx hy H S, charge_le_loss hx hy
    (Finset.sum_nonneg (s := S) (fun i _ => hp i)) H v]

end
end Journal.QuantumOrder
