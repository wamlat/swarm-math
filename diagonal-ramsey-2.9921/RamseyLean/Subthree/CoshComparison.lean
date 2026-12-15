import Subthree.SchurComparison

/-! Average the hyperbolic cosine series over a pair of independent weighted rows. -/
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

lemma average_series {f : W → W → ℕ → ℝ} {v : W → W → ℝ}
    (μ : Weights W) (h : ∀ i j, HasSum (f i j) (v i j)) :
    HasSum (fun p => μ.avg fun i j => f i j p) (μ.avg v) := by
  unfold Weights.avg
  exact hasSum_sum (s := univ) fun i _ =>
    hasSum_sum (s := univ) fun j _ => (h i j).mul_left (μ.mass i * μ.mass j)

lemma cosh_series (μ : Weights W) (R : W → W → ℝ) (a : ℝ) :
    HasSum (fun p : ℕ => (a^(2*p)/((2*p).factorial:ℝ)) *
      μ.avg (fun i j => R i j ^ (2*p))) (μ.avg fun i j => cosh (a*R i j)) := by
  simp_rw [← Weights.avg_scale]
  refine average_series (f := fun i j (p : ℕ) =>
    a^(2*p)/((2*p).factorial:ℝ)*R i j ^ (2*p)) μ (fun i j => ?_)
  simpa only [mul_pow,div_mul_eq_mul_div] using Real.hasSum_cosh (a*R i j)

lemma cosh_compare (μ : Weights W) (hr : (Matrix.of R).PosSemidef)
    (hs : (Matrix.of S).PosSemidef) (h : (Matrix.of R - Matrix.of S).PosSemidef) (a : ℝ) :
    μ.avg (fun i j => cosh (a*S i j)) ≤ μ.avg (fun i j => cosh (a*R i j)) := by
  refine hasSum_le (fun p => ?_) (cosh_series μ S a) (cosh_series μ R a)
  apply mul_le_mul_of_nonneg_left (moment_compare μ hr hs h _)
  rw [pow_mul]
  positivity


end Residual

end Subthree.Frob
