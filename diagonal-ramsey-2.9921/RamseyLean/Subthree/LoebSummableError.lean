import Subthree.LoebConditionalError

/-! A summable sequence of nonnegative integral budgets forces convergence to zero on a common full set. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Types p × Ω → ℝ}
  {K : ∀ i, W i → ℝ} {g : Point W → ℝ} {b : ℝ}

theorem summable_error {T : Type} [MeasurableSpace T] {ρ : Measure T}
    {G : ℕ → T → ℝ} {d : ℕ → ℝ} (hi : ∀ n, Integrable (G n) ρ)
    (hn : ∀ n z, 0 ≤ G n z) (hd : Summable d) (hb : ∀ n, (∫ z, G n z ∂ρ) ≤ d n) :
    ∀ᵐ z ∂ρ, Tendsto (fun n => G n z) atTop (𝓝 0) := by
  have hm (n) := (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hs := Summable.of_nonneg_of_le (fun n => integral_nonneg (μ := ρ) (hn n)) hb hd
  have ht : (∫⁻ z, ∑' n, ENNReal.ofReal (G n z) ∂ρ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall (hn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) ht] with z hz
  have hh := (ENNReal.summable_toReal hz.ne).tendsto_atTop_zero
  simpa only [ENNReal.toReal_ofReal (hn _ _)] using hh

end Subthree.Frob.Loeb
