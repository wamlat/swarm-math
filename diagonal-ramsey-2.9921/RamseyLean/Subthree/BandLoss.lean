import Subthree.OverlapLoss

/-! The discarded overlap costs at most the inverse cutoff times a fixed moment bound. -/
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

lemma loss_bound (h : D.Cut n t F) (hp : Prior μ x n d b a C) :
    t * ‖encode μ μ (kernel x) - encode μ μ (projected x F)‖ ≤
      b^2 * ‖encode μ μ D.N‖ := by
  have hn := hp.power
  have ht := h.level
  have he : t * ‖1-F‖ ≤ b*n * ‖encode μ μ D.N‖ := by
    apply le_trans _ (D.compression_bound hp)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact h.loss
  apply (mul_le_mul_of_nonneg_left
    (lost_norm h.projection hp.variance (div_pos hp.cost hn).le) ht.le).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he (div_pos hp.cost hn).le).trans_eq
  field_simp

omit [DecidableEq W] in
lemma lost_moments (hf : IsProj F) (p : ℕ) :
    μ.avg (fun i j => (kernel x i j - projected x F i j)^p) ≤ gramMoment μ x p := by
  simp only [lost_kernel hf]
  exact compressed_moments hf.compl.bound μ x p

end Band

end Residual

end Subthree.Frob
