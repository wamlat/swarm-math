import Subthree.RetentionTensorOperator

/-! A linear coordinate change on every slot carries Gaussian moments into Gaussian moments with the transformed covariance. -/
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

omit [Fintype I] in
lemma amplify_copies (e : B × D ≃ A) (M : Matrix I J ℝ) (x : Vec (B → J)) :
    amplify A M * Tensor.copies e x = Tensor.copies e (amplify B M * x) := by
  ext i
  change (∑ j : A → J, (∏ a, M (i a) (j a)) * ∏ d, x (fun k => j (e (k,d))) ()) =
    ∏ d, ∑ j : B → J, (∏ k, M (i (e (k,d))) (j k)) * x j ()
  rw [Fintype.prod_sum,← (unpack e J).sum_comp]
  apply sum_congr rfl
  intro j _
  rw [prod_mul_distrib,← e.prod_comp,Fintype.prod_prod_type,Finset.prod_comm]
  rfl

omit [Fintype I] in
theorem amplify_gaussian (A : Type) [Fintype A] [DecidableEq A]
    (M : Matrix I J ℝ) (x : Vec (Bool → J)) :
    amplify A M * Wick.gaussian A x = Wick.gaussian A (amplify Bool M * x) := by
  simp only [Wick.gaussian,Matrix.mul_sum,amplify_copies]

end Subthree.Frob.Residual.Retain
