import Subthree.ProductCost

/-! Exact entropy charge of two shifts against one standard Gaussian. -/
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

def pureShift (x : Vec I) := slide (fun i => x i ())

omit [DecidableEq I] in
lemma shift_paid (x : Vec I) : Charged (stdLaw I) (pureShift x) 1 (‖x‖^2/2) := by
  have h := charged_exp (integral (fun i => x i ()) (b := fun _ => 1) (fun i => one_pos))
  simpa [stretch,weight,surplus,gain,rent,fee,pureShift,squares,Finset.sum_div] using h

omit [DecidableEq I] in
lemma shift_product (x y : Vec I) (z : I → ℝ) :
    pureShift x z * pureShift y z = exp ⟪x,y⟫ * pureShift (x+y) z := by
  simp only [pureShift,slide,← Real.exp_add,entries,Matrix.add_apply]
  congr 1
  simp only [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq I] in
lemma shifts_paid (x y : Vec I) :
    Charged (stdLaw I) (fun z => pureShift x z * pureShift y z)
      (exp ⟪x,y⟫) (‖x+y‖^2/2) := by
  simp_rw [shift_product]
  simpa only [mul_one] using (shift_paid (x+y)).scale (exp ⟪x,y⟫)

end Normal
end Subthree.Ent
