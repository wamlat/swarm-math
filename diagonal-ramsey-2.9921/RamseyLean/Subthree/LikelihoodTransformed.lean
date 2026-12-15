import Subthree.LikelihoodNormalTensor

/-! Apply an arbitrary rectangular map to independent normals. The covariance and every test tensor transform together. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable [DecidableEq I] [DecidableEq A]

omit [Fintype J] in
lemma covariance_image (M : Matrix J I ℝ) :
    amplify Bool M * pairTensor (1 : Matrix I I ℝ) = pairTensor (M*Mᵀ) := by
  ext t
  rw [Matrix.mul_apply,← (Equiv.boolArrowEquivProd I).symm.sum_comp,Fintype.sum_prod_type]
  simp [amplify,pairTensor,Tensor.vec,Equiv.boolArrowEquivProd_symm_apply,
    Matrix.one_apply,Matrix.mul_apply]

theorem transformed_word (M : Matrix J I ℝ) (Z : Vec (A → J)) :
    Integrable (fun w : I → ℝ => ⟪word (fun _ : A => M * Tensor.vec w),Z⟫) (Frame.stdLaw I) ∧
    (∫ w : I → ℝ, ⟪word (fun _ : A => M * Tensor.vec w),Z⟫ ∂Frame.stdLaw I) =
      ⟪gaussian A (pairTensor (M*Mᵀ)),Z⟫ := by
  have he := standard_word ((amplify A M)ᵀ * Z)
  simp only [← move_left,amplify_word,amplify_gaussian,covariance_image] at he
  exact he

end Subthree.Frob.Residual.Retain
