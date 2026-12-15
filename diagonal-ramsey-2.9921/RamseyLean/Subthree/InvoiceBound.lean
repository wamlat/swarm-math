import Subthree.CorrectionCost

/-! Separate the signed correction from the entropy and covariance contributions. -/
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

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b s : ℝ}
  {h : W → ℝ} {k : V → ℝ}

variable {w : W → V → ℝ} {a c d : ℝ}

def jointBill (w : W → V → ℝ) (s : ℝ) (x : W → Vec I) (S : V → Shape I) (i : W) (j : V) :=
  xlog (w i j) + w i j * (S j).feeSum + s * (w i j * ‖x i + (S j).mat * x i‖^2)

omit [DecidableEq J] in
lemma invoice_bound (hw : MarginalCap μ ν w) (hs : 0 ≤ s)
    (x : W → Vec I) (S : V → Shape I) (u : W → Vec J) (v : V → Vec J)
    (hu : μ.mean (fun i => ‖u i‖^2) ≤ c) (hv : ν.mean (fun j => ‖v j‖^2) ≤ c) :
    μ.mean (fun i => ν.mean fun j => invoice (w i j) (expense s (x i) (S j) (u i) (v j))) ≤
      μ.mean (fun i => ν.mean (jointBill w s x S i)) + 4*s*c := by
  have he (i : W) (j : V) :
      invoice (w i j) (expense s (x i) (S j) (u i) (v j)) =
        jointBill w s x S i j + s * (w i j * (‖u i+v j‖^2/2)) := by
    unfold invoice expense jointBill
    ring
  simp only [he,Weights.mean_add,Weights.mean_scale]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (hw.correction_cost u v hu hv) hs).trans_eq
  ring

end Normal
end Subthree.Ent
