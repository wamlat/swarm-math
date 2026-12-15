import Subthree.RotatedCost

/-! Express the gain and the cost in the original matrix coordinates. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

def shiftVector (t : ℝ) (x : Vec I) (i : I) := √(2*t) * x i ()

namespace Shape
variable (S : Shape I) (x : Vec I) {t : ℝ}

lemma axis_shift (t : ℝ) (i : I) :
    S.axis (shiftVector t x) i = √(2*t) * (S.basis.Qᵀ * x) i () := by
  change (S.basis.Qᵀ * (√(2*t) • x)) i () = _
  rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]

lemma quad :
    ⟪x,S.mat * x⟫ = ∑ i, S.d i * ((S.basis.Qᵀ * x) i ())^2 := by
  rw [mat,Axes.mat,Matrix.mul_assoc,Matrix.mul_assoc,real_inner_comm,
    move_left,entries]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diagonal_mul,pow_two,mul_assoc]

lemma gain_eq (ht : 0 ≤ t) :
    surplus S.scale (S.axis (shiftVector t x)) = t * ⟪x,S.mat * x⟫ := by
  rw [surplus,S.quad,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [gain,S.scale_sq,S.axis_shift,mul_pow,Real.sq_sqrt (by positivity)]
  ring

lemma axis_action (i : I) :
    (S.basis.Qᵀ * (x + S.mat * x)) i () = (1+S.d i) * (S.basis.Qᵀ * x) i () := by
  rw [Matrix.mul_add,← Matrix.mul_assoc,mat,Axes.mat,Matrix.mul_assoc S.basis.Q,S.basis.ortho.cancel,
    Matrix.mul_assoc,Matrix.add_apply,Matrix.diagonal_mul,add_mul,one_mul]

lemma rent_eq (ht : 0 ≤ t) :
    rent S.scale (S.axis (shiftVector t x)) = S.feeSum + t * ‖x + S.mat*x‖^2 := by
  rw [rent,Finset.sum_add_distrib,feeSum]
  congr 1
  rw [← S.basis.ortho.transpose.norm_left,squares,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [S.axis_action,S.axis_shift,S.scale_sq,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end Shape

end Normal
end Subthree.Ent
