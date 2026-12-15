import Subthree.PivotProductPowers

/-! A fourth moment of a factor controls the squared entropy integrand. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

open Ent

lemma xlog_sq (x : ℝ) : xlog x ^ 2 ≤ 1 + x^4 := by
  have he : xlog x ^ 2 = xlog |x| ^ 2 := by
    simp only [xlog,Real.log_abs,mul_pow,sq_abs]
  rw [he]
  have hh := xlog_parabola (abs_nonneg x) 0
  have hl := xlog_line (abs_nonneg x) 0
  simp only [neg_zero,exp_zero,zero_mul,one_mul,zero_add,sub_zero,sq_abs] at hh hl
  rcases le_total (xlog |x|) 0 with hn|hn
  · have hc : -xlog |x| ≤ 1 := by linarith only [hl,abs_nonneg x]
    have hq := pow_le_pow_left₀ (neg_nonneg.mpr hn) hc 2
    rw [neg_sq,one_pow] at hq
    exact hq.trans (le_add_of_nonneg_right (by positivity))
  apply (pow_le_pow_left₀ hn hh 2).trans
  rw [← pow_mul]
  exact le_add_of_nonneg_left zero_le_one

lemma xlog_mean (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :
    μ.mean (fun w => Weighted.energy ν (fun y => xlog (T w y))) ≤
      1 + powerAvg μ ν T 2 := by
  unfold Weighted.energy powerAvg
  rw [← μ.mean_const 1,← Weights.mean_add]
  refine μ.mean_mono fun w => ?_
  rw [← ν.mean_const 1,← Weights.mean_add]
  exact ν.mean_mono fun y => xlog_sq _


end Pivot

end Residual

end Subthree.Frob
