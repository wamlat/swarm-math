import Subthree.ResidualShape

/-! Select precisely the columns on which the positive approximation has appreciable error. -/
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

def flag (η : ℝ) : ℝ := if η*c < ‖M-T.P‖ then 1 else 0

lemma flag_mem (η : ℝ) : T.flag η = 0 ∨ T.flag η = 1 := by unfold flag; split <;> simp

lemma detect (hc : 0 < c) (he : 0 < η) :
    ‖M-T.P‖ - η*c ≤
      (1+η) * (T.flag η * (-⟪M,(T.shape hc he).mat⟫) - c*T.flag η) := by
  unfold flag
  split
  · rename_i h
    have hn := (mul_pos he hc).trans h
    have hp : 0 < T.den η := add_pos_of_nonneg_of_pos T.nn (mul_pos he hn)
    have hv : T.den η ≤ (1+η) * ‖M-T.P‖ := by
      rw [add_mul,one_mul]
      exact add_le_add (T.threshold_le hc) le_rfl
    rw [one_mul,mul_one,T.shape_mat,real_inner_smul_right,T.pairing,neg_mul,neg_neg]
    apply le_of_mul_le_mul_left _ hp
    apply (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h.le)).trans
    rw [mul_left_comm (T.den η) (1+η),mul_sub (T.den η),mul_inv_cancel_left₀ hp.ne',den]
    exact le_of_eq (by ring)
  · rename_i h
    rw [zero_mul,mul_zero,sub_zero,mul_zero]
    exact sub_nonpos.mpr (le_of_not_gt h)

end Cut
end Normal
end Subthree.Ent
