import Subthree.CoshComparison

/-! An average exponential estimate for every kernel dominated by the original overlap. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

lemma cosh_sandwich (ha : 0 ≤ a) (v : ℝ) :
    exp (a*|v|) ≤ 2*cosh (a*v) ∧ cosh (a*v) ≤ exp (a*|v|) := by
  rw [← Real.cosh_abs,abs_mul,abs_of_nonneg ha,Real.cosh_eq]
  have hp := mul_nonneg ha (abs_nonneg v)
  have hl := Real.exp_le_exp.mpr (neg_le_self hp)
  constructor <;> linarith only [hl,Real.exp_pos (-(a*|v|))]

theorem exp_compare (hr : (Matrix.of R).PosSemidef) (hs : (Matrix.of S).PosSemidef)
    (h : (Matrix.of R - Matrix.of S).PosSemidef) (ha : 0 ≤ a) (he : Weighted.ExpRows μ R a b) :
    μ.avg (fun i j => exp (a*|S i j|)) ≤ 2*b := by
  apply (μ.avg_mono (fun i j => (cosh_sandwich ha (S i j)).1)).trans
  rw [Weights.avg_scale]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (cosh_compare μ hr hs h a).trans
  apply (μ.avg_mono (fun i j => (cosh_sandwich ha (R i j)).2)).trans
  rw [Weights.avg_rows]
  exact μ.mean_le he

theorem absolute_moments (ha : 0 < a) (h : μ.avg (fun i j => exp (a*|R i j|)) ≤ b)
    (p : ℕ) : μ.avg (fun i j => |R i j|^p) ≤ Weighted.momentBound a b p := by
  have hp : 0 < (p.factorial : ℝ) := by positivity
  rw [Weighted.momentBound,le_div_iff₀' (by positivity),← Weights.avg_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  rw [← Weights.avg_scale]
  apply μ.avg_mono
  intro i j
  rw [← mul_pow,← div_le_iff₀' hp]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _


end Residual

end Subthree.Frob
