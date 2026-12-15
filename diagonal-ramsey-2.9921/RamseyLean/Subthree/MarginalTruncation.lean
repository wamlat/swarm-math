import Subthree.CorrectionTrace

/-! The scalar factor used to cap a marginal at two and the cost in removed mass. -/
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

def trim (x : ℝ) := (max 1 (x/2))⁻¹

lemma trim_pos (x : ℝ) : 0 < trim x := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))

lemma trim_le (x : ℝ) : trim x ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)

lemma trim_bound (x : ℝ) : trim x * x ≤ 2 := by
  rw [trim,inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _))]
  linarith only [le_max_right (1:ℝ) (x/2)]

def upperLoss (x : ℝ) := max 0 (x-1) ^ 2

lemma upperLoss_nn (x : ℝ) : 0 ≤ upperLoss x := sq_nonneg _

lemma upperLoss_lower (x : ℝ) : x - 2 ≤ upperLoss x := by
  unfold upperLoss
  rcases le_total 0 (x-1) with hp|hn
  · rw [max_eq_right hp]
    nlinarith only [sq_nonneg (x-3/2)]
  rw [max_eq_left hn]
  linarith only [hn]

lemma trim_loss (μ : Weights W) (f : W → ℝ) :
    μ.mean (fun i => f i - trim (μ.mean f)*f i) ≤ μ.mean (fun i => upperLoss (f i)) := by
  rw [Weights.mean_sub,Weights.mean_scale,trim]
  rcases le_total (μ.mean f/2) 1 with h|h
  · rw [max_eq_left h,inv_one,one_mul,sub_self]
    exact μ.mean_nonneg fun _ => upperLoss_nn _
  have hp : 0 < μ.mean f := by linarith only [h]
  rw [max_eq_right h,show (μ.mean f/2)⁻¹*μ.mean f = 2 by field_simp,
    ← μ.mean_const 2,← Weights.mean_sub]
  exact μ.mean_mono (fun _ => upperLoss_lower _)

end Normal
end Subthree.Ent
