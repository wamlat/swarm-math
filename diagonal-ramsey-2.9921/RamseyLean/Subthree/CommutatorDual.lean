import Subthree.SylvesterEnergy

/-! Test the commutator by duality to avoid constructing an auxiliary factorization. -/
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

def Charge (R Y : Matrix W W ℝ) (b : ℝ) :=
  ∀ Z : Matrix W W ℝ, 2*⟪Z,Y⟫ ≤ ‖R*Z‖^2+b

lemma sandwich_test (hr : Rᵀ = R) (X Z : Matrix W W ℝ)
    (hz : R*Z+Z*R = R*X-X*R) :
    ⟪Z,R*R*X-X*(R*R)⟫ = ‖R*X-X*R‖^2 := by
  have he : R*R*X-X*(R*R) = R*(R*X-X*R)+(R*X-X*R)*R := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [he,inner_add_right,← real_inner_self_eq_norm_sq]
  conv_rhs =>
    lhs
    rw [← hz]
  rw [inner_add_left,move_left,move_right,hr]

theorem Charge.commutator (h : Charge R Y b) (hp : R.PosSemidef)
    (he : R*R*X-X*(R*R) = Y-Yᵀ) :
    ‖R*X-X*R‖^2 ≤ 2*b := by
  obtain ⟨Z,hz⟩ := sylvester hp X
  have hs := sandwich_test (positive_symm hp) X Z hz
  rw [he,inner_sub_right,← inner_transpose Z Yᵀ,Matrix.transpose_transpose] at hs
  have hn := h (-Zᵀ)
  rw [inner_neg_left,Matrix.mul_neg,norm_neg] at hn
  have hu := sylvester_cost hp Z
  rw [hz] at hu
  linarith only [hn,h Z,hs,hu]


end Coupling

end Subthree.Frob
