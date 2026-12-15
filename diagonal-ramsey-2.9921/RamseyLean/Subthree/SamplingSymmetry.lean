import Subthree.WitnessCompareLog

/-! Bound the exponential moment of one centered draw by symmetrization with an independent copy. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

lemma reflect (μ : Weights V) (f : V → ℝ) (t : ℝ) :
    μ.avg (fun v w => exp (t*(f v - f w))) =
      μ.avg (fun v w => cosh (t*(f v - f w))) := by
  have he : μ.avg (fun v w => exp (t*(f v - f w))) =
      μ.avg (fun v w => exp (-(t*(f v - f w)))) := by
    rw [Weights.avg_rows,Weights.avg_columns]
    simp only [← mul_neg,neg_sub]
  have hh := congrArg (fun x => (μ.avg (fun v w => exp (t*(f v - f w))) + x) / 2) he
  rw [show ∀ x : ℝ, (x+x)/2 = x by intro x; ring] at hh
  simp only [Weights.avg_rows,cosh_eq,div_eq_mul_inv,Weights.mean_right,Weights.mean_add]
  simpa only [Weights.avg_rows,div_eq_mul_inv] using hh

lemma centered_exp (μ : Weights V) (hf : ∀ v, |f v| ≤ B) (t : ℝ) :
    μ.mean (fun v => exp (t*(f v - μ.mean f))) ≤ exp (t^2*(2*B^2)) := by
  have hv : μ.mean (fun v => exp (t*(f v - μ.mean f))) ≤
      μ.avg (fun v w => exp (t*(f v - f w))) := by
    rw [Weights.avg_rows]
    apply μ.mean_mono
    intro v
    simpa only [Weights.mean_scale,Weights.mean_sub,Weights.mean_const] using
      exp_mean μ (fun w => t*(f v - f w))
  rw [reflect,Weights.avg_rows] at hv
  apply hv.trans
  refine μ.mean_le fun v => μ.mean_le fun w => ?_
  apply (Real.cosh_le_exp_half_sq _).trans
  apply Real.exp_le_exp.mpr
  have hh : |f v - f w| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf v) (hf w))
  rw [mul_pow]
  have he := sq_le_sq.mpr (hh.trans (le_abs_self _))
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]


end Sampling

end Subthree
