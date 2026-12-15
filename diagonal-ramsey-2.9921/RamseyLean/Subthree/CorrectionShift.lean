import Subthree.FactorValues

/-! Scale the auxiliary shifts so their overlap contributes exactly the signed correction. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

omit [DecidableEq I] in
lemma paid_correction (x y : Vec I) {s : ℝ} (hs : 0 ≤ s) :
    Charged (stdLaw I) (fun z => pureShift (√s • x) z * pureShift (√s • y) z)
      (exp (s*⟪x,y⟫)) (s * ‖x+y‖^2/2) := by
  have he := shifts_paid (√s • x) (√s • y)
  rwa [real_inner_smul_left,real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt hs,
    ← smul_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hs] at he

lemma paid_shape (S : Shape I) (x : Vec I) {s : ℝ} (hs : 0 ≤ s) :
    Charged (stdLaw I) (fun z => slide (shiftVector s x) z * S.density z)
      (exp (s * S.form x)) (S.feeSum + s * ‖x + S.mat*x‖^2) :=
  charged_exp (S.paid hs x)

end Normal
end Subthree.Ent
