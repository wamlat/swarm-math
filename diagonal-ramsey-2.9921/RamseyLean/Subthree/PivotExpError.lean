import Subthree.PivotAdditive

/-! Exponential remainder estimates valid for either sign of the logarithm. -/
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

open Ent Tails
variable {ξ u₀ : ℝ}

lemma exp_remainder (t : ℝ) :
    |Real.exp t-1-t| ≤ t^2 * (1+Real.exp t) := by
  have h := Real.add_one_le_exp t
  have hd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hd
  rw [abs_of_nonneg (by linarith only [h] : 0 ≤ Real.exp t-1-t)]
  apply le_trans (b := t*(Real.exp t-1)) (by linarith only [hd])
  rcases le_total 0 t with hp|hp
  · linarith only [mul_le_mul_of_nonneg_left hd hp,sq_nonneg t]
  linarith only [mul_le_mul_of_nonpos_left h hp,mul_nonneg (sq_nonneg t) (Real.exp_pos t).le]

lemma xlog_sq_log {x : ℝ} (hx : 0 < x) :
    x * (Real.log x)^2 ≤ 4 * (1+x^2) := by
  have h := xlog_sq (√x)
  rw [Ent.xlog,Real.log_sqrt hx.le,mul_pow,Real.sq_sqrt hx.le,
    show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hx.le] at h
  linarith only [h]

lemma exp_fraction {x : ℝ} (hx : 0 < x) (hp : 0 ≤ ξ) (hu : ξ ≤ 1) :
    Real.exp (ξ * log x) ≤ 1+x := by
  rcases le_total (log x) 0 with h|h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp h)).trans
      (le_add_of_nonneg_right hx.le)
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← Real.le_log_iff_exp_le hx]
  exact mul_le_of_le_one_left h hu


end Pivot

end Residual

end Subthree.Frob
