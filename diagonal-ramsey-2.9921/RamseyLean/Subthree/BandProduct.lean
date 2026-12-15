import Subthree.PartialContraction

/-! The product kernel in the compression step is positive and has bounded Frobenius norm. -/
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

def N (i j : W) := kernel x i j * kernel D.z i j

lemma N_positive : (Matrix.of D.N).PosSemidef :=
  (kernel_positive x).hadamard (kernel_positive D.z)

lemma N_mass : μ.avg (fun i j => D.N i j * kernel x i j) = D.mass := by
  rw [← D.mixed_mass]
  congr 1
  funext i j
  unfold N
  ring

lemma N_norm_sq : ‖encode μ μ D.N‖^2 ≤
    μ.avg (fun i j => kernel x i j ^ 4) + μ.avg (fun i j => kernel x i j ^ 8) := by
  have he := D.moments 4
  apply le_trans _ (add_le_add le_rfl he)
  rw [encode_norm,Mixed.err,← Weights.avg_add,← Weights.avg_rows]
  apply μ.avg_mono
  intro i j
  rw [N]
  nlinarith only [sq_nonneg (kernel x i j ^ 2 - kernel D.z i j ^ 2),
    sq_nonneg (kernel x i j * kernel D.z i j)]

lemma N_bound {d : ℝ} (h : Prior μ x n d b a C) :
    ‖encode μ μ D.N‖ ≤ √(Weighted.momentBound a C 4 + Weighted.momentBound a C 8) := by
  apply Real.le_sqrt_of_sq_le
  apply D.N_norm_sq.trans
  have h₄ := h.moments 4
  have h₈ := h.moments 8
  simp only [Even.pow_abs (show Even 4 by decide),Even.pow_abs (show Even 8 by decide)] at h₄ h₈
  exact add_le_add h₄ h₈


end Band

end Residual

end Subthree.Frob
