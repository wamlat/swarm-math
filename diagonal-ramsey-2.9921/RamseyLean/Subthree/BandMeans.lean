import Subthree.BandTest

/-! The first two quadratic expectations are controlled by the trace and squared norm of the block covariance. -/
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

lemma p_mean (h : D.Cut n t F) (hp : Prior μ x n d b a C) (v : Vec I) :
    μ.mean (fun w => D.p n F w v) ≤ b/n * (t⁻¹ * ‖v‖^2) := by
  simp only [p_eq]
  apply (hp.variance.columns (D.block n F v)).trans
  apply mul_le_mul_of_nonneg_left _ (div_pos hp.cost hp.power).le
  exact action_bound (D.scaled_symm h) h.scaled_op v

lemma p₂_mean (hp : Prior μ x n d b a C) (F : Matrix I I ℝ) (v : Vec I) :
    μ.mean (fun w => D.p₂ n F w v) ≤ b/n * ‖D.Q n F v‖^2 :=
  hp.variance.measure _

lemma p_bound (h : D.Cut n t F) (hp : Prior μ x n d b a C) {k : ℝ}
    {v : V → Vec I} (hv : ∀ y, ‖v y‖^2 ≤ k*n) (ν : Weights V) :
    μ.mean (fun w => ν.mean (fun y => D.p n F w (v y))) ≤ t⁻¹ * (b*k) := by
  rw [Weights.mean_comm]
  apply ν.mean_le
  intro y
  apply (D.p_mean h hp _).trans
  have hn := hp.power
  have ht := h.level
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv y) (by positivity : 0 ≤ t⁻¹))
    (div_pos hp.cost hn).le).trans_eq
  field_simp

lemma p₂_bound (hp : Prior μ x n d b a C) (F : Matrix I I ℝ) (v : V → Vec I) (ν : Weights V) :
    μ.mean (fun w => ν.mean (fun y => D.p₂ n F w (v y))) ≤
      b/n * ν.mean (fun y => ‖D.Q n F (v y)‖^2) := by
  rw [Weights.mean_comm,← Weights.mean_scale]
  exact ν.mean_mono fun y => D.p₂_mean hp _ _


end Band

end Residual

end Subthree.Frob
