import Subthree.LikelihoodCompatibility

/-! The Wick tensor of the identity matrix is the exact moment tensor of independent standard normals. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable [DecidableEq I] (t : A → I)

variable [DecidableEq A]

theorem standard_tensor :
    (∫ w : I → ℝ, ∏ a, w (t a) ∂Frame.stdLaw I) =
      gaussian A (pairTensor (1 : Matrix I I ℝ)) t () := by
  rw [fiber_integral,← Fintype.card_congr (fibersEquiv t),gaussian,Matrix.sum_apply]
  simp only [compatibility_test,sum_boole]
  exact congrArg Nat.cast (Fintype.card_subtype (Compatible t))

theorem standard_word (Z : Vec (A → I)) :
    Integrable (fun w : I → ℝ => ⟪word (fun _ : A => Tensor.vec w),Z⟫) (Frame.stdLaw I) ∧
    (∫ w : I → ℝ, ⟪word (fun _ : A => Tensor.vec w),Z⟫ ∂Frame.stdLaw I) =
      ⟪gaussian A (pairTensor (1 : Matrix I I ℝ)),Z⟫ := by
  have hi (t : A → I) (_ : t ∈ univ) := (fiber_integrable t).mul_const (Z t ())
  simp only [entries,word,Tensor.vec,Matrix.of_apply]
  exact ⟨integrable_finsetSum _ hi,by
    rw [integral_finsetSum _ hi]
    simp only [integral_mul_const,standard_tensor]⟩

end Subthree.Frob.Residual.Retain
