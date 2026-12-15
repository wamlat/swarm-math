import Subthree.ScalarFraction

/-! A quadratic variational bound in the eigenbasis of the square root. -/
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

variable [DecidableEq W] {A : Axes W} {e : W → ℝ}

def score (R Z : Matrix W W ℝ) (t : ℝ) := 2*⟪R,Z⟫ - (1-t)*‖Z‖^2 - t*‖R*Z‖^2

lemma score_rotate (A : Axes W) (e : W → ℝ) (Z : Matrix W W ℝ) (t : ℝ) :
    score (A.mat e) Z t = score (Matrix.diagonal e) (A.Qᵀ*Z*A.Q) t := by
  rw [score,score,Axes.mat,move_right,move_left,Matrix.transpose_transpose,
    A.ortho.norm_right,A.ortho.transpose.norm_left,
    Matrix.mul_assoc (A.Q*Matrix.diagonal e) A.Qᵀ Z,
    Matrix.mul_assoc A.Q (Matrix.diagonal e),A.ortho.norm_left,
    ← Matrix.mul_assoc (Matrix.diagonal e) (A.Qᵀ*Z),A.ortho.norm_right,Matrix.mul_assoc A.Qᵀ]

lemma score_diagonal (e : W → ℝ) (Z : Matrix W W ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    score (Matrix.diagonal e) Z t ≤ test (fun i => e i^2) (fun i => (e i^2)^2) t := by
  simp only [score,test,inner_entries,norm_square,Matrix.diagonal_mul,mul_sum,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply le_trans _ (show ∑ j : W, (if i = j then fraction (e i^2) ((e i^2)^2) t else 0)
      ≤ fraction (e i^2) ((e i^2)^2) t by simp)
  apply sum_le_sum
  intro j _
  rw [Matrix.diagonal_apply]
  split
  · exact scalar_upper _ _ ht
  exact zero_upper _ _ ht

lemma score_bound (A : Axes W) (e : W → ℝ) (Z : Matrix W W ℝ)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    score (A.mat e) Z t ≤ test (fun i => e i^2) (fun i => (e i^2)^2) t :=
  (score_rotate A e Z t).trans_le (score_diagonal e _ ht)


end Coupling

end Subthree.Frob
