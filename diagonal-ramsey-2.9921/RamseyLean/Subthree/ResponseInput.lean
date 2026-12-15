import Subthree.ResponseTest

/-! Both orientations of the retained graph matrix supply the response hypotheses with explicit constants. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {u δ c r : ℝ}

def rowFourth (u δ c : ℝ) :=
  Weighted.momentBound (rate u δ c / (2/c)) (Weighted.rowBudget u δ) 4

def columnFourth (u δ c : ℝ) :=
  Weighted.momentBound (rate u δ c / (2/c)) (2*exp 1) 4

lemma input_rows (h : Weighted.Input μ ν L n r u δ c) :
    Data μ ν L n ((2+C u δ)/(c/2)) (Weighted.cost u δ c) (1/c) (rowFourth u δ c) := by
  have hc := h.tests.param
  refine ⟨from_input h,h.budget.le,h.op,by positivity,r,h.power.trans_le h.low,
    by rw [one_div,inv_mul_eq_div]; exact h.high,?_⟩
  simpa only [columnFourth,rowFourth,Even.pow_abs (by decide : Even 4)] using h.control.1.tail.avg h.rate_pos 4

lemma input_columns (h : Weighted.Input μ ν L n r u δ c) :
    Data ν μ (Weighted.flip L) n ((2+C u δ)/(c/2)) (Weighted.cost u δ c)
      (1/c) (columnFourth u δ c) := by
  have hc := h.tests.param
  refine ⟨(from_input h).flip,h.budget.le,h.op.adj h.budget,by positivity,r,
    h.power.trans_le h.low,by rw [one_div,inv_mul_eq_div]; exact h.high,?_⟩
  simpa only [columnFourth,rowFourth,Even.pow_abs (by decide : Even 4)] using h.control.2.tail.avg h.rate_pos 4

end Normal
end Subthree.Ent
