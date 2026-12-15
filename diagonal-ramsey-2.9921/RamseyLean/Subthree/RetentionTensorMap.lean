import Subthree.RunJointMoments

/-! Coordinate changes act on pure tensors and weighted moments one slot at a time. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable [DecidableEq A] {B D : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

def amplify (A : Type) [Fintype A] (M : Matrix I J ℝ) :
    Matrix (A → I) (A → J) ℝ := Matrix.of fun i j => ∏ a, M (i a) (j a)

omit [Fintype I] in
lemma amplify_word (M : Matrix I J ℝ) (x : A → Vec J) :
    amplify A M * word x = word (fun a => M * x a) := by
  ext i
  simp only [amplify,word,Tensor.vec,Matrix.of_apply,Matrix.mul_apply,
    Fintype.prod_sum,prod_mul_distrib]

omit [Fintype I] in
lemma amplify_moment (A : Type) [Fintype A] [DecidableEq A] (M : Matrix I J ℝ)
    (μ : Weights W) (x : W → Vec J) (f : W → ℝ) :
    amplify A M * moment μ (fun w => word fun _ : A => x w) f =
      moment μ (fun w => word fun _ : A => M * x w) f := by
  simp only [moment,meanVec,Matrix.mul_sum,Matrix.mul_smul,amplify_word]

omit [Fintype I] [Fintype J] in
lemma amplify_split (p : A) (M : Matrix I J ℝ) :
    amplify A M = Frob.Slots.relabel (Quad.kron M (amplify (Rest p) M))
      (Trim.expose p I) (Trim.expose p J) := by
  ext i j
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun a => M (i a) (j a)) p

lemma amplify_empty [IsEmpty A] (M : Matrix I J ℝ) : Op (amplify A M) 1 := by
  apply Tensor.op_of_cols zero_le_one
  intro y
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [squares,Matrix.mul_apply,amplify]

end Subthree.Frob.Residual.Retain
