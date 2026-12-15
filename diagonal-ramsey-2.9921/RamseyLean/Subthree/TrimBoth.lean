import Subthree.MarginalTruncation

/-! Cap both marginals with a single product of factors. -/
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

def trimmed (μ : Weights W) (ν : Weights V) (w : W → V → ℝ) (i : W) (j : V) :=
  (trim (ν.mean (w i))*trim (μ.mean (fun l => w l j))) * w i j

lemma trimmed_cap (μ : Weights W) (ν : Weights V) (hw : ∀ i j, 0 ≤ w i j) :
    MarginalCap μ ν (trimmed μ ν w) := by
  refine ⟨fun i j => mul_nonneg (mul_nonneg (trim_pos _).le (trim_pos _).le) (hw _ _),?_,?_⟩
  · intro i
    apply le_trans _ (trim_bound (ν.mean (w i)))
    rw [← Weights.mean_scale]
    apply ν.mean_mono
    intro j
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (trim_pos _).le (trim_le _)) (hw _ _)
  intro j
  apply le_trans _ (trim_bound (μ.mean (fun i => w i j)))
  rw [← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (trim_pos _).le (trim_le _)) (hw _ _)

lemma trimmed_le (μ : Weights W) (ν : Weights V) (hw : ∀ i j, 0 ≤ w i j) (i : W) (j : V) :
    trimmed μ ν w i j ≤ w i j :=
  mul_le_of_le_one_left (hw i j)
    ((mul_le_of_le_one_right (trim_pos _).le (trim_le _)).trans (trim_le _))

end Normal
end Subthree.Ent
