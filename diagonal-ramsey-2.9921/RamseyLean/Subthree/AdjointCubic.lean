import Subthree.RectangularLift

/-! A direct cubic inequality transfers mean squared output to mean squared output of the adjoint composition. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

def meanEnergy (μ : Weights W) (x : W → Vec I) (A : Matrix J I ℝ) :=
  μ.mean (fun i => ‖A*x i‖^2)

lemma meanEnergy_pair (μ : Weights W) (x : W → Vec I) (A : Matrix J I ℝ) :
    meanEnergy μ x A = ⟪(analysis μ x)ᵀ*analysis μ x,Aᵀ*A⟫ := by
  rw [meanEnergy,← analysis_norm,analysis_map,cross]

lemma gram_pos (A : Matrix J I ℝ) : (Aᵀ*A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

theorem adjoint_cubic (μ : Weights W) (x : W → Vec I) (A : Matrix J I ℝ) :
    meanEnergy μ x A ^ 3 ≤ gramMoment μ x 2 * ‖A‖^2 * meanEnergy μ x (Aᵀ*A) := by
  have hp := gram_pos A
  have hh := cubic_trace (gram_pos (analysis μ x)) hp
  rw [covariance_norm,gram_columns] at hh
  rwa [meanEnergy_pair,meanEnergy_pair,positive_symm hp]

lemma dyad_moment (μ : Weights W) (x : W → Vec I) (p : ℕ) :
    gramMoment μ (liftTwo x) p = gramMoment μ x (2*p) := by
  simp only [gramMoment,lift_kernel,pow_mul]

end Localize

end Residual

end Subthree.Frob
