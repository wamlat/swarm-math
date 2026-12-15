import Subthree.JointSupport

/-! Marginal bounds of two suffice to pay for every nonnegative row or column contribution. -/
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

structure MarginalCap (μ : Weights W) (ν : Weights V) (w : W → V → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  row : ∀ i, ν.mean (w i) ≤ 2
  col : ∀ j, μ.mean (fun i => w i j) ≤ 2

lemma MarginalCap.flip (hw : MarginalCap μ ν w) : MarginalCap ν μ (fun j i => w i j) :=
  ⟨fun i j => hw.nonneg j i,hw.col,hw.row⟩

lemma MarginalCap.row_cost (hw : MarginalCap μ ν w) (hh : ∀ i, 0 ≤ h i) :
    μ.mean (fun i => ν.mean (fun j => w i j * h i)) ≤ 2 * μ.mean h := by
  rw [← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  rw [Weights.mean_right]
  exact mul_le_mul_of_nonneg_right (hw.row i) (hh i)

lemma MarginalCap.col_cost (hw : MarginalCap μ ν w) (hk : ∀ j, 0 ≤ k j) :
    μ.mean (fun i => ν.mean (fun j => w i j * k j)) ≤ 2 * ν.mean k := by
  rw [Weights.mean_comm]
  exact hw.flip.row_cost hk

lemma norm_pair {G : Type} [NormedAddCommGroup G] (x y : G) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

end Normal
end Subthree.Ent
