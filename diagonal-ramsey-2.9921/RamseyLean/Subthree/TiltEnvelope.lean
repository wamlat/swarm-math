import Subthree.QuadraticTilt

/-! A scalar bound with a quadratic error and a leading term independent of the size of the covariance perturbation. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

lemma exp_linear {u a : ℝ} (h : u ≤ a) :
    exp u ≤ 1 + exp a * |u| := by
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hi
  have ht := mul_le_mul_of_nonneg_left (le_abs_self u) (exp_pos u).le
  have hh := mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (abs_nonneg u)
  linarith

lemma envelope {a d c B u m y : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hu : u ≤ a) (hm : |u| ≤ c*y) (hy : 0 ≤ y) (he : m ≤ B + d*y) :
    exp u * m ≤ B + 1 + (exp a * (c*B+d))^2 * y^2 := by
  have hx := (exp_linear hu).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (exp_pos _).le))
  apply (mul_le_mul_of_nonneg_left he (exp_pos u).le).trans
  rw [mul_add]
  apply (add_le_add (mul_le_mul_of_nonneg_right hx hb)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (mul_nonneg hd hy))).trans
  have hh := sq_nonneg (exp a*(c*B+d)*y-1)
  nlinarith only [hh,sq_nonneg (exp a*(c*B+d)*y)]

end Normal
end Subthree.Ent
