import Subthree.EnergyTrace

/-! The energy kernel has trace norm of order at most the graph power. -/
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

lemma energy_nuclear (h : D.Cut n t F) (hp : Prior μ x n d b a C)
    (ν : Weights V) (v : V → Vec I) :
    nuclear (encode μ ν (fun w y => D.energy n F w (v y))) ≤
      b*n*‖encode μ μ D.N‖ * √(√(gramMoment μ x 8) * √(gramMoment ν v 4)) := by
  simp only [energy,D.block_mul h.power.le]
  apply (energy_trace μ ν D.z v _).trans
  apply mul_le_mul (h.norm hp) _ (Real.sqrt_nonneg _)
    ((norm_nonneg _).trans (h.norm hp))
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (D.moments 4)) (Real.sqrt_nonneg _)


end Band

end Residual

end Subthree.Frob
