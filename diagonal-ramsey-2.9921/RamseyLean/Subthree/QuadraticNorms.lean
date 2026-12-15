import Subthree.QuadraticRows

/-! The second and fourth Schatten bounds in the normalization of
the rectangular generators. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

lemma feature_norm (μ : Weights W) (x : W → Vec I) :
    ‖features μ x x‖^2 = μ.mean (fun w => (‖x w‖^2)^2) := by
  rw [features,row_length]
  apply congrArg μ.mean
  funext w
  rw [Observe.squareLength,pow_two]
  simp only [pow_two]
  rw [feature_sum,real_inner_self_eq_norm_sq,pow_two]

lemma feature_gram (μ : Weights W) (x : W → Vec I) :
    ‖(features μ x x)ᵀ * features μ x x‖^2 = gramMoment μ x 4 := by
  rw [← gram_norm,feature_kernel,encode_norm,gramMoment,Weights.avg_rows]
  simp only [Mixed.err,kernel,← pow_two,← pow_mul]
  rfl

lemma SG.second (h : SG μ x n k C) :
    ‖features μ x x‖ ≤ C * √(n:ℝ) := by
  have hc := zero_le_one.trans h.one
  apply le_of_sq_le_sq _ (by positivity)
  rw [feature_norm]
  exact μ.mean_le fun w => pow_le_pow_left₀ (sq_nonneg _) (h.length w) _

lemma SG.fourth (h : SG μ x n k C) :
    ‖(features μ x x)ᵀ * features μ x x‖ ≤ C^2 * 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [feature_gram]
  simpa using h.kernel 2

end Quad
end Subthree.Frob
