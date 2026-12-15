import Subthree.ActionHilbert

/-! Explicit reciprocal cutoff bound for the second quadratic term. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

lemma Q_mean (h : D.Cut n t F) (ν : Weights V) (v : V → Vec I) :
    ν.mean (fun y => ‖D.Q n F (v y)‖^2) ≤
      (t⁻¹ * (n * √D.mass)) * √(gramMoment ν v 4) := by
  have ht := h.level
  apply (family_average (D.scaled_symm h) h.scaled_op (by positivity) ν v).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := Real.le_sqrt_of_sq_le h.scaled_norm
  rwa [Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq h.power.le] at he

lemma second_bound (h : D.Cut n t F) (hp : Prior μ x n d b a C)
    (ν : Weights V) (v : V → Vec I) :
    μ.mean (fun w => ν.mean (fun y => D.p₂ n F w (v y))) ≤
      t⁻¹ * (b * √D.mass * √(gramMoment ν v 4)) := by
  apply (D.p₂_bound hp F v ν).trans
  have hn := h.power
  apply (mul_le_mul_of_nonneg_left (D.Q_mean h ν v) (div_pos hp.cost hn).le).trans_eq
  field_simp


end Band

end Residual

end Subthree.Frob
