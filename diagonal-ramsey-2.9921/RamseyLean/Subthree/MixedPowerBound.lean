import Subthree.SecondQuadratic

/-! Pair two tensor means to bound a mixed power moment after a contraction. -/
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

lemma power_pair (μ : Weights W) (ν : Weights V) (x : W → Vec I) (v : V → Vec I) (p : ℕ) :
    ⟪powerMean μ x p,powerMean ν v p⟫ =
      μ.mean (fun i => ν.mean fun y => ⟪x i,v y⟫ ^ p) := by
  rw [real_inner_comm]
  simp only [powerMean,mean_test]
  apply congrArg μ.mean
  funext i
  rw [real_inner_comm]
  simp only [mean_test,power_scalar]

lemma mixed_power (μ : Weights W) (ν : Weights V) (x : W → Vec I) (v : V → Vec J)
    {M : Matrix I J ℝ} (ho : Op M 1) (p : ℕ) :
    μ.mean (fun i => ν.mean fun y => ⟪x i,M*v y⟫ ^ p) ≤
      √(gramMoment μ x p) * √(gramMoment ν v p) := by
  rw [← power_pair μ ν x (fun y => M*v y) p]
  apply (inner_le _ _).trans
  apply mul_le_mul _ _ (norm_nonneg _) (Real.sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (power_square μ x p).le
  apply Real.le_sqrt_of_sq_le
  rw [power_square]
  exact compressed_moments ho ν v p

lemma higher_prior {d : ℝ} (hp : Prior μ x n d b a C) (p : ℕ) :
    gramMoment μ x p ≤ Weighted.momentBound a C p := by
  apply le_trans _ (hp.moments p)
  apply μ.avg_mono
  intro i j
  rw [← abs_pow]
  exact le_abs_self _


end Residual

end Subthree.Frob
