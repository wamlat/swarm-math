import Subthree.CorrectionShift

/-! One row shift and one covariance, with a separate pair of shifts and marginal factors. -/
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

def weightAt (s h k z : ℝ) := (h*k) * exp (s*z)

def rowDensity (s h : ℝ) (x : Vec I) (b : Vec J) (z : (I → ℝ) × (J → ℝ)) :=
  h * (slide (shiftVector s x) z.1 * pureShift (√s • b) z.2)

def colDensity (s k : ℝ) (S : Shape I) (c : Vec J) (z : (I → ℝ) × (J → ℝ)) :=
  k * (S.density z.1 * pureShift (√s • c) z.2)

def expense (s : ℝ) (x : Vec I) (S : Shape I) (b c : Vec J) :=
  S.feeSum + s * ‖x+S.mat*x‖^2 + s*‖b+c‖^2/2

omit [DecidableEq J] in
lemma paid_joint (h k : ℝ) (x : Vec I) (S : Shape I) (b c : Vec J)
    {s : ℝ} (hs : 0 ≤ s) :
    Charged ((stdLaw I).prod (stdLaw J))
      (fun z => rowDensity s h x b z * colDensity s k S c z)
      (weightAt s h k (S.form x + ⟪b,c⟫)) (expense s x S b c) := by
  have he := ((paid_shape S x hs).prod (paid_correction b c hs)).scale (h*k)
  rw [← Real.exp_add,← mul_add] at he
  have hf : (fun z => rowDensity s h x b z * colDensity s k S c z) =
      fun z => h*k*(slide (shiftVector s x) z.1 * S.density z.1 *
        (pureShift (√s • b) z.2 * pureShift (√s • c) z.2)) := by
    funext z
    unfold rowDensity colDensity
    ring
  rw [hf]
  exact he

end Normal
end Subthree.Ent
