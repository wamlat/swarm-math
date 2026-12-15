import Subthree.PointShift

/-! The series of shifted factorial averages is an exponential series, also for the absolute coefficients. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}

def seriesValue (r : ℕ) (t b : ℝ) := exp (t*b) * (b^r / (r.factorial:ℝ))

lemma shift_abs (r : ℕ) (t : ℝ) (k : ℕ) : |shift r t k| = shift r |t| k := by
  simp only [shift,abs_div,abs_pow,Nat.abs_cast]

lemma shift_expectation (r : ℕ) (t b c : ℝ) :
    HasSum (fun k => shift r t k * (c * b^(r+k))) (c * seriesValue r t b) := by
  have he : HasSum (fun k : ℕ => (t*b)^k / (k.factorial:ℝ)) (exp (t*b)) :=
    by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  apply ((he.mul_right (b^r / (r.factorial:ℝ))).mul_left c).congr_fun
  intro k
  unfold shift
  rw [pow_add,mul_pow]
  ring

end Subthree.Poisson
