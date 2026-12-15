import Subthree.BandCoordinates

/-! Three expressions for the selected squared eigenvalue mass and its upper bound. -/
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

lemma norm_mass : ‖encode μ μ (kernel D.z)‖^2 = D.mass := by
  rw [← analysis_left,gram_norm,D.diag_eq,diag_norm]
  rfl

lemma mass_moment : μ.avg (fun i j => kernel D.z i j ^ 2) = D.mass := by
  rw [← D.norm_mass,encode_norm,Mixed.err,Weights.avg_rows]

lemma inner_mass :
    ⟪encode μ μ (kernel (liftTwo x)),encode μ μ (kernel D.z)⟫ = D.mass := by
  rw [← analysis_left,← analysis_left,lift_analysis,swap_pair,real_inner_self_eq_norm_sq,
    D.mixed_eq,D.basis.q.ortho.norm_left,diag_norm]
  rfl

lemma mixed_mass :
    μ.avg (fun i j => kernel x i j ^ 2 * kernel D.z i j) = D.mass := by
  rw [← D.inner_mass,encode_inner,Weights.avg_rows]
  simp only [lift_kernel]

lemma moments (p : ℕ) :
    μ.avg (fun i j => kernel D.z i j ^ p) ≤ μ.avg (fun i j => kernel x i j ^ (2*p)) := by
  have he := compressed_moments (Op.transpose D.coeff_op zero_le_one) μ (liftTwo x) p
  simp only [lift_kernel,← pow_mul] at he
  exact he

lemma mass_le : D.mass ≤ μ.avg (fun i j => kernel x i j ^ 4) := by
  rw [← D.mass_moment]
  exact D.moments 2

lemma mass_nn : 0 ≤ D.mass := by rw [← D.norm_mass]; exact sq_nonneg _

lemma row_eq :
    encode μ μ (kernel D.z) = D.basis.p.mat (fun i => D.keep (D.basis.d i)*D.basis.d i) := by
  rw [← analysis_left,D.transform,D.basis.transfer,one_smul,coeff,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.diagonal_transpose]
  have he : Matrix.diagonal D.pick * Matrix.diagonal D.pick = Matrix.diagonal D.pick := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext D.pick_sq)
  simp only [Axes.mat,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal D.pick) (Matrix.diagonal D.pick), he]
  rfl


end Band

end Residual

end Subthree.Frob
