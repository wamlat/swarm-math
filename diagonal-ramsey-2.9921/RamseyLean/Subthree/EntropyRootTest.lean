import Subthree.EntropySpectralSupport

/-! A contraction against a shifted square root only pays the shift on its own Frobenius norm. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

namespace MomentAxes
variable (D : MomentAxes μ z)

lemma test_transpose (ha : 0 ≤ a) (hz : ∀ v, ‖z v‖ ≤ C) (ho : Op A 1) :
    ‖D.rad a * Aᵀ‖ ≤ √(C^2 + a*‖A‖^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [Frob.cross,D.rad_symm,D.rad_sq ha,inner_add_left,
    real_inner_smul_left,← move_left A 1 A,
    Matrix.mul_one,real_inner_self_eq_norm_sq]
  apply add_le_add_left
  rw [momentMatrix, ← analysis_right, ← Localize.meanEnergy_pair]
  exact μ.mean_le fun i => pow_le_pow_left₀ (norm_nonneg _)
    ((ho _).trans (by rw [one_mul]; exact hz i)) _

lemma test_left (ha : 0 ≤ a) (hz : ∀ v, ‖z v‖ ≤ C) (ho : Op A 1) :
    ‖(D.rad a)ᵀ * A‖ ≤ √(C^2 + a*‖A‖^2) := by
  rw [D.rad_symm]
  simpa only [Matrix.transpose_transpose, Matrix.frobenius_norm_transpose] using
    D.test_transpose ha hz (Op.transpose ho zero_le_one)

lemma test_right (ha : 0 ≤ a) (hz : ∀ v, ‖z v‖ ≤ C) (ho : Op A 1) :
    ‖A * (D.rad a)ᵀ‖ ≤ √(C^2 + a*‖A‖^2) := by
  rw [← Matrix.frobenius_norm_transpose (A * _), Matrix.transpose_mul,
    Matrix.transpose_transpose]
  exact D.test_transpose ha hz ho

end MomentAxes

end Ent

end Subthree
