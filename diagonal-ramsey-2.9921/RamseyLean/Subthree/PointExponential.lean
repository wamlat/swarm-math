import Subthree.PointInversion

/-! The same series computes exponential moments for every real argument, even under a nonnegative weight. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {X : Ω → ℕ} {w : Ω → ℝ} {b c : ℝ}

theorem WeightedMoments.exponential (h : WeightedMoments μ X w b c) (hw : ∀ ω, 0 ≤ w ω)
    (t : ℝ) :
    Integrable (fun ω => w ω * exp (t * X ω)) μ ∧
    (∫ ω, w ω * exp (t * X ω) ∂μ) = c * exp ((exp t-1)*b) := by
  have he : (∫ ω, w ω * exp (t * X ω) ∂μ) = c * exp ((exp t-1)*b) := by
    simpa only [sub_add_cancel,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
      seriesValue,pow_zero,Nat.factorial_zero,div_one,mul_comm t (↑(X _):ℝ),Real.exp_nat_mul]
      using h.series hw 0 (exp t-1)
  refine ⟨?_,he⟩
  by_cases hc : c = 0
  · have ht : (∫ ω, w ω ∂μ) = 0 := by
      simpa only [Nat.descFactorial_zero,Nat.cast_one,mul_one,hc,zero_mul] using (h 0).2
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg hw h.base).mp ht] with ω hω
    change w ω = 0 at hω
    rw [hω,zero_mul]
    rfl
  by_contra hi
  rw [integral_undef hi] at he
  exact mul_ne_zero hc (exp_pos _).ne' he.symm

end Subthree.Poisson
