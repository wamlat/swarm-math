import Subthree.PivotExpError

/-! A uniform second order bound for the penalty power near one, including zero. -/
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

lemma size_poly (x : ℝ) :
    4 * (1+x^2) * (2+x) ≤ 24 * (1+x^4) := by
  nlinarith only [sq_nonneg (x-1),sq_nonneg (x-x^2),sq_nonneg (x^2-1),sq_nonneg (x^2)]

lemma power_remainder {x : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ ξ) (hu : ξ ≤ 1) :
    |x^(1+ξ) - x - ξ*xlog x| ≤ 24*ξ^2*(1+x^4) := by
  rcases hx.eq_or_lt with hz|hx
  · rw [← hz,Real.zero_rpow (by positivity : 1+ξ ≠ 0),xlog_zero]
    simp
    positivity
  have he : x^(1+ξ) - x - ξ*xlog x =
      x*(Real.exp (ξ * log x) - 1 - ξ*log x) := by
    rw [Real.rpow_add hx,Real.rpow_one,Real.rpow_def_of_pos hx,xlog]
    ring_nf
  rw [he,abs_mul,abs_of_pos hx]
  apply (mul_le_mul_of_nonneg_left (exp_remainder _) hx.le).trans
  calc
    _ = ξ^2 * ((x * (log x)^2)*(1+Real.exp (ξ * log x))) := by ring
    _ ≤ ξ^2 * (4 * (1+x^2) * (2+x)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul (xlog_sq_log hx)
        (by linarith only [exp_fraction hx hp hu]) (by positivity) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (size_poly _) (sq_nonneg _)).trans_eq (by ring)


end Pivot

end Residual

end Subthree.Frob
