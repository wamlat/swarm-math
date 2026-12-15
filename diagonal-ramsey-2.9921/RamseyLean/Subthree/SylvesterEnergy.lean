import Subthree.SylvesterTest

/-! The two quadratic penalties for the Sylvester test have a common budget. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

lemma sylvester (h : R.PosSemidef) (X : Matrix W W ℝ) :
    ∃ Z, R*Z+Z*R = R*X-X*R := by
  classical
  obtain ⟨A,e,rfl⟩ := axes R (positive_symm h)
  have he := h.conjTranspose_mul_mul_same A.Q
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,A.diag,
    Matrix.posSemidef_diagonal_iff] at he
  exact sylvester_axes A he X

lemma mixed_positive (h : R.PosSemidef) (Z : Matrix W W ℝ) :
    0 ≤ ⟪R*Z,Z*R⟫ := by
  obtain ⟨z⟩ := positive_root h
  have he : ‖z.S*Z*z.S‖^2 = ⟪R*Z,Z*R⟫ := by
    rw [← real_inner_self_eq_norm_sq,move_right,z.symm,Matrix.mul_assoc (z.S*Z),
      z.square,real_inner_comm,Matrix.mul_assoc z.S Z,move_left,z.symm,
      ← Matrix.mul_assoc z.S z.S,z.square,real_inner_comm]
  exact (sq_nonneg _).trans_eq he

lemma sylvester_cost (h : R.PosSemidef) (Z : Matrix W W ℝ) :
    ‖R*Z‖^2+‖R*Zᵀ‖^2 ≤ ‖R*Z+Z*R‖^2 := by
  rw [← Matrix.frobenius_norm_transpose (R*Zᵀ),Matrix.transpose_mul,
    Matrix.transpose_transpose,positive_symm h,norm_add_sq_real]
  linarith only [mixed_positive h Z]


end Coupling

end Subthree.Frob
