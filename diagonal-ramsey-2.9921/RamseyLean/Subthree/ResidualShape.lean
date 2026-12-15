import Subthree.TraceCap

/-! The normalized negative residual is a valid covariance test, even when the residual vanishes. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {c a η : ℝ}

namespace Cut
variable {M : Matrix I I ℝ} (T : Cut M c)

def den (η : ℝ) := T.a + η*‖M-T.P‖

lemma den_nn (he : 0 < η) : 0 ≤ T.den η :=
  add_nonneg T.nn (mul_nonneg he.le (norm_nonneg _))

lemma shape_lower (hc : 0 < c) (he : 0 < η) (i : I) :
    η/(1+η) ≤ 1 + (-(T.den η)⁻¹ * T.e i) := by
  rcases (T.den_nn he).eq_or_lt with hz|hp
  · rw [← hz,_root_.inv_zero,neg_zero,zero_mul,add_zero]
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [neg_mul,← sub_eq_add_neg,le_sub_comm,inv_mul_le_iff₀ hp,
    show 1 - η/(1+η) = 1/(1+η) by field_simp; ring,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (T.upper i) (by positivity : 0 ≤ 1+η)).trans
  unfold den
  rw [mul_add,mul_one,mul_comm T.a η]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.threshold_le hc) he.le)

def shape (hc : 0 < c) (he : 0 < η) : Shape I where
  basis := T.Q
  d i := -(T.den η)⁻¹ * T.e i
  pos i := (by positivity : 0 < η/(1+η)).trans_le (T.shape_lower hc he i)

lemma shape_mat (hc : 0 < c) (he : 0 < η) :
    (T.shape hc he).mat = -(T.den η)⁻¹ • (M-T.P) := by
  change T.Q.mat (fun i => -(T.den η)⁻¹ * T.e i) = _
  rw [T.Q.smul,T.residual]

lemma safe (hc : 0 < c) (he : 0 < η) :
    (T.shape hc he).Safe η⁻¹ (η/(1+η)) := by
  refine ⟨?_,T.shape_lower hc he⟩
  rw [T.shape_mat, norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (T.den_nn he))]
  rcases (T.den_nn he).eq_or_lt with hz|hp
  · rw [← hz,_root_.inv_zero,zero_mul]
    positivity
  rw [inv_mul_le_iff₀ hp,← div_eq_mul_inv,le_div_iff₀ he,mul_comm]
  exact le_add_of_nonneg_left T.nn

end Cut
end Normal
end Subthree.Ent
