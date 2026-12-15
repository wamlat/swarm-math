import Subthree.CrossEvaluation

/-! A uniform trace norm estimate for the energy kernel of a matrix family. -/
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

lemma feature_norm (μ : Weights W) (x : W → Vec I) :
    ‖(analysis μ (liftTwo x))ᵀ*analysis μ (liftTwo x)‖ = √(gramMoment μ x 4) := by
  rw [lift_analysis,gramMoment,← lift_moment,Real.sqrt_sq (norm_nonneg _)]

theorem energy_trace (μ : Weights W) (ν : Weights V) (z : W → Vec J) (v : V → Vec K)
    (A : J → Matrix I K ℝ) :
    nuclear (encode μ ν (fun w y => ‖applyAll A (v y) * z w‖^2)) ≤
      ‖sumGram A‖ * √(√(gramMoment μ z 4) * √(gramMoment ν v 4)) := by
  have he : (fun w y => ‖applyAll A (v y)*z w‖^2) =
      fun w y => ⟪liftTwo z w,crossMap A * liftTwo v y⟫ :=
    funext fun w => funext fun y => crossMap_eval A (v y) (z w)
  rw [he,analysis_inner]
  apply (sandwich_cost _ _ _).trans_eq
  rw [feature_norm,feature_norm,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (crossMap_norm A)]


end Residual

end Subthree.Frob
