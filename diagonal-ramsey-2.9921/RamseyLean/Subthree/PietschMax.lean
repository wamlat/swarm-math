import Subthree.PietschMix

/-! Maximize average image length on the closed Frobenius unit ball. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

def width (ν : Weights V) (z : V → Vec I) (Z : Matrix I I ℝ) :=
  ν.mean (fun y => ‖Z*z y‖)

theorem widest (ν : Weights V) (z : V → Vec I) :
    ∃ Z, ‖Z‖ ≤ 1 ∧ ∀ Y, ‖Y‖ ≤ 1 → width ν z Y ≤ width ν z Z := by
  let := FiniteDimensional.proper ℝ (Matrix I I ℝ)
  have hc : Continuous (width ν z) := by
    unfold width Weights.mean
    apply continuous_finsetSum
    intro y _
    apply continuous_const.mul
    apply Continuous.norm
    exact LipschitzWith.continuous (K := ⟨‖z y‖,norm_nonneg _⟩)
      (LipschitzWith.of_dist_le_mul fun X Y => by
        simp only [dist_eq_norm,← Matrix.sub_mul]
        exact (op_of_frob _ _).trans_eq (mul_comm _ _))
  obtain ⟨Z,hz,h⟩ := (isCompact_closedBall (0 : Matrix I I ℝ) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ hc.continuousOn
  exact ⟨Z,by simpa using hz,fun Y hy => h (by simpa using hy)⟩


end Pietsch

end Subthree
