import Subthree.RunPenalty

/-! Inner products of normalized columns recover the dual overlap. -/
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

omit [Fintype V] in
lemma scaled_kernel (μ : Weights W) (T : W → V → ℝ) (s : ℝ) (y z : V) :
    Tensor.kernel (column μ (fun w v => T w v / s)) y z =
      Weighted.gram μ (Weighted.flip T) s y z / s := by
  rw [Tensor.kernel,Tensor.entries,Weighted.gram_eq]
  simp only [column,Tensor.vec,Matrix.of_apply,Weights.mean,Weighted.flip,Finset.sum_div]
  apply sum_congr rfl
  intro w _
  rw [show √(μ.mass w) * (T w y / s) * (√(μ.mass w) * (T w z / s)) =
    (√(μ.mass w))^2 * (T w y * T w z) / s / s by ring,Real.sq_sqrt (μ.nonneg w)]

lemma normalized_fourth (μ : Weights W) (ν : Weights V) (T : W → V → ℝ)
    (hn : 0 < n) (hs : n ≤ s)
    (h : ν.avg (fun y z => |Weighted.gram μ (Weighted.flip T) s y z|^4) ≤ C) :
    n^2 * gramMoment ν (column μ (fun w v => T w v / s)) 4 ≤ C / n^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm (n^2),mul_assoc,← sq,← pow_mul]
  rw [mul_comm,gramMoment,← Weights.avg_scale]
  refine (ν.avg_mono ?_).trans h
  intro y z
  rw [scaled_kernel,div_pow,mul_div_assoc',Even.pow_abs (by decide : Even 4)]
  have hp := hn.trans_le hs
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hs _) (by positivity)

end Pivot

end Residual

end Subthree.Frob
