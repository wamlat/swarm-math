import Subthree.PointShiftLimit

/-! Interchange the shifted binomial series and expectation using absolute convergence of the factorial averages. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {X : Ω → ℕ} {w : Ω → ℝ} {b c : ℝ}

def WeightedMoments (μ : Measure Ω) (X : Ω → ℕ) (w : Ω → ℝ) (b c : ℝ) :=
  ∀ k : ℕ, Integrable (fun ω => w ω * (X ω).descFactorial k) μ ∧
    (∫ ω, w ω * ((X ω).descFactorial k:ℝ) ∂μ) = c * b^k

theorem WeightedMoments.series (h : WeightedMoments μ X w b c) (hw : ∀ ω, 0 ≤ w ω)
    (r : ℕ) (t : ℝ) :
    (∫ ω, w ω * ((t+1)^(X ω-r) * ((X ω).choose r:ℝ)) ∂μ) = c * seriesValue r t b := by
  let F (k : ℕ) (ω : Ω) := shift r t k * (w ω * ((X ω).descFactorial (r+k):ℝ))
  have hi (k) : Integrable (F k) μ := (h (r+k)).1.const_mul _
  have he (ω) : (∑' k, F k ω) = w ω * ((t+1)^(X ω-r) * ((X ω).choose r:ℝ)) := by
    exact (((shift_sum r (X ω) t).mul_left (w ω)).congr_fun fun k => mul_left_comm _ _ _).tsum_eq
  have hs : Summable (fun k => ∫ ω, ‖F k ω‖ ∂μ) := by
    refine ((shift_expectation r |t| b c).congr_fun ?_).summable
    intro k
    simp only [F,Real.norm_eq_abs,abs_mul,shift_abs,abs_of_nonneg (hw _),Nat.abs_cast]
    rw [integral_const_mul,(h _).2]
  simp_rw [← he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  exact ((shift_expectation r t b c).congr_fun fun k => by
    dsimp only [F]
    rw [integral_const_mul,(h _).2]).tsum_eq

end Subthree.Poisson
