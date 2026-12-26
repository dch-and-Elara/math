import FineCaps.Lift
import RateBridge.Asymptotics

namespace Journal.CapsReady

open Journal.Gaussian Journal.SectorEffort Journal.ActiveBins
open Journal.FineTests Journal.FineCaps Journal.ExactSteering
open Filter
open scoped Topology

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ}

private theorem mul_rpow_le_one_of_le {x a κ t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (haκ : a ≤ κ) (hx : x ≤ t ^ (-a)) : x * t ^ κ ≤ 1 := by
  calc
    x * t ^ κ ≤ t ^ (-a) * t ^ κ := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg ht.le _)
    _ = t ^ (κ - a) := by rw [← Real.rpow_add ht, neg_add_eq_sub]
    _ ≤ 1 := Real.rpow_le_one ht.le ht₁ (sub_nonneg.mpr haκ)

/-- SectorEffort's fine-index bound gives the cap argument's count condition
at the same cutoff exponent used by TotalEffort. -/
theorem fine_index_card_mul_le_one (F : FineSectors d s ρ σ η ε t ζ)
    (hζ : 0 < ζ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hcount : (Fintype.card F.Index : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ))) :
    (Fintype.card F.Index : ℝ) * t ^ (10 * ((d : ℝ) + 1) * ζ) ≤ 1 := by
  apply mul_rpow_le_one_of_le ht ht₁ _ hcount
  nlinarith only [hζ, mul_nonneg (Nat.cast_nonneg d) hζ.le]

/-- The full projection grid bound controls each active-index count,
uniformly in the fine sectors and their labels. -/
theorem eventually_active_index_card_mul_le_one (d : ℕ) {σ ζ : ℝ}
    (hσ : 1 / 2 < σ) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ (s ρ η ε : ℝ) (F : FineSectors d s ρ σ η ε t ζ), ∀ i,
      (Fintype.card (ActiveIndex F (10 * ((d : ℝ) + 1) * ζ) i) : ℝ) *
        t ^ (10 * ((d : ℝ) + 1) * ζ) ≤ 1 := by
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  filter_upwards [ht, eventually_activeIndex_card_le d σ hσ hζ] with t ht hcount
  intro s ρ η ε F i
  apply mul_rpow_le_one_of_le ht.1 ht.2.le _ (hcount s ρ η ε _ F i)
  nlinarith only [hζ, mul_nonneg (Nat.cast_nonneg d) hζ.le]

/-- Choose the coarse diameter, radial tolerance and fine mesh before the
coarse gap, tariff and policy. Every actual fine-sector family with the
SectorEffort count bound then admits the lifted caps. -/
theorem eventually_caps_ready (d : ℕ) {σ γ D U : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hD : 0 < D) (hgap : signalRadius σ * D < 2)
    (hbound : ExactBound.{0, 0} d D U) :
    ∃ ρ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ ζ > (0 : ℝ),
      ∀ s > (0 : ℝ), ∀ᶠ t in cheapLimit,
        ∀ η ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ∀ (n : ℕ) (p : FiniteQuantumPolicy d n), NearGain σ γ t p.toNonSignaling →
            ∀ F : FineSectors d s ρ σ η ε t ζ,
              (Fintype.card F.Index : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ)) →
              ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m),
                Nonempty (LiftedCaps F (10 * ((d : ℝ) + 1) * ζ) p U m) := by
  obtain ⟨ρ, hρ, εtest, hεtest, β, hβ, htests⟩ := eventually_fine_tests d hσ hγ hD hgap
  let ε₀ := min εtest (1 / 16)
  have hε₀ : 0 < ε₀ := lt_min hεtest (by norm_num)
  let a := (d : ℝ) + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let ζ := β / (440 * a)
  have hden : 0 < 440 * a := mul_pos (by norm_num) ha₀
  have hζ : 0 < ζ := div_pos hβ hden
  have hζmul : ζ * (440 * a) = β := div_mul_cancel₀ _ hden.ne'
  have hζβ : 8 * ζ < β := by
    calc
      8 * ζ < (440 * a) * ζ := mul_lt_mul_of_pos_right (by linarith only [ha]) hζ
      _ = β := by rw [mul_comm, hζmul]
  let κ := 10 * ((d : ℝ) + 1) * ζ
  have hκ : 0 < κ := mul_pos (mul_pos (by norm_num) ha₀) hζ
  have hrate : 11 * κ ≤ β / 2 := by
    change 11 * (10 * a * ζ) ≤ β / 2
    nlinarith only [hζmul, hβ]
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  refine ⟨ρ, hρ, ε₀, hε₀, ζ, hζ, ?_⟩
  intro s hs
  filter_upwards [ht, RateBridge.rareMassScale_eventually_pos σ,
    htests s hs ζ hζ hζβ, eventually_active_index_card_mul_le_one d hσ hζ] with
    t ht hMass htests hrows
  intro η ε hε hε' n p hp F hcount
  obtain ⟨hsector, hcross⟩ := htests ρ η ε hρ le_rfl hε.le
    (hε'.trans (min_le_left _ _)) n p hp F
  exact FineCaps.sector_lift F κ p hbound ht.1 ht.2 hMass hκ hrate
    (fine_index_card_mul_le_one F hζ ht.1 ht.2.le hcount) (hrows s ρ η ε F)
    hsector (fun i j hij hd => hcross i j hij hd.le)

#print axioms fine_index_card_mul_le_one
#print axioms eventually_active_index_card_mul_le_one
#print axioms eventually_caps_ready

end
end Journal.CapsReady
