import Subthree.OrthogonalLaw

/-! A covariance change may use its own axes at every column. The row likelihood uses a common coordinate system. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

structure Shape (I : Type) [Fintype I] [DecidableEq I] where
  basis : Axes I
  d : I → ℝ
  pos : ∀ i, 0 < 1 + d i

namespace Shape
variable (S : Shape I)

def scale (i : I) := √(1 + S.d i)
def mat := S.basis.mat S.d
def axis := turn S.basis.Qᵀ
def density (z : I → ℝ) := stretch S.scale (S.axis z)
def feeSum := ∑ i, fee (S.scale i)

lemma scale_pos (i : I) : 0 < S.scale i := Real.sqrt_pos.mpr (S.pos i)
lemma scale_sq (i : I) : (S.scale i)^2 = 1 + S.d i := Real.sq_sqrt (S.pos i).le

lemma density_nn (z : I → ℝ) : 0 ≤ S.density z :=
  Finset.prod_nonneg fun i _ => (weight_pos (S.scale_pos i) _).le

lemma cost (s : I → ℝ) :
    let c := surplus S.scale (S.axis s)
    Cost (stdLaw I) (fun z => slide s z * S.density z)
      (exp c) (exp c * (c + rent S.scale (S.axis s))) := by
  have h := Cost.via (turn_meas _) (turn_law S.basis.ortho.transpose)
    (integral (S.axis s) S.scale_pos)
  simp only [axis,turn_slide S.basis.ortho.transpose] at h
  exact h

lemma fee_le {ε : ℝ} (he : 0 < ε) (hs : ∀ i, ε ≤ 1 + S.d i) :
    S.feeSum ≤ ‖S.mat‖^2 / (2*ε) := by
  rw [mat,Axes.norm_sq,Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have ht := fee_bound (S.scale_pos i) he (by rw [S.scale_sq]; exact hs i)
  rw [S.scale_sq,add_sub_cancel_left] at ht
  exact ht

end Shape

end Normal
end Subthree.Ent
