import Subthree.TwoRowRectangles

/-! The weighted sum of the rectangle averages is exactly the mean of the selected weights. -/
noncomputable section
namespace Subthree.Frob
open Overlaps Real Filter Finset Ultra Cells
open scoped Topology Classical
variable {W I A : Type} [Fintype I] [Fintype A]

variable [Fintype W]

omit [Fintype I] [Fintype A] in
lemma rect_as_mean (μ : Weights W) (X : W × W → ℝ) (S T : Finset W) :
    Averaging.rect μ μ (fun u v => X (u,v)) S T =
      (Wick.squared μ).mean (fun w => if w.1 ∈ S ∧ w.2 ∈ T then X w else 0) := by
  simp only [Weights.mean,Wick.squared,Fintype.sum_prod_type,Averaging.rect]
  simp [mul_ite,ite_and]

lemma TwoRow.mean (D : TwoRow W I A) (μ : Weights W) (X : W × W → I → ℝ) :
    (∑ c : I × A × A, Averaging.rect μ μ (fun u v => X (u,v) c.1) (D.left c) (D.right c)) =
      (Wick.squared μ).mean (fun w => ∑ u ∈ D.picks w, X w u) := by
  have he (c : I × A × A) := rect_as_mean μ (fun w => X w c.1) (D.left c) (D.right c)
  simp only [he]
  rw [Residual.Flat.sum_mean]
  exact congrArg (Wick.squared μ).mean (funext fun w => D.expand w (X w))

end Subthree.Frob
