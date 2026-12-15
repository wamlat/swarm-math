import Subthree.ResidualTest

/-! Write the linear statistic in terms of the actual matrix response and average the spectral test over columns. -/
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

variable {c η δ : ℝ}

def answer (μ : Weights W) (L : W → V → ℝ) (x : W → Vec I) (y : V) :=
  -Quad.cov μ x (fun i => L i y)

omit [DecidableEq I] [Fintype I] [Fintype V] in
lemma answer_symm (μ : Weights W) (L : W → V → ℝ) (x : W → Vec I) (y : V) :
    (answer μ L x y)ᵀ = answer μ L x y := by
  rw [answer,Matrix.transpose_neg,Quad.cov_symm]

omit [DecidableEq I] [Fintype V] in
lemma answer_pair (μ : Weights W) (L : W → V → ℝ) (x : W → Vec I) (y : V) (M : Matrix I I ℝ) :
    -⟪answer μ L x y,M⟫ = μ.mean (fun i => L i y * ⟪x i,M * x i⟫) := by
  simp only [answer,inner_neg_left,neg_neg,Quad.cov,sum_inner,real_inner_smul_left,
    move_right (x _) (x _)ᵀ M,Matrix.transpose_transpose,Weights.mean]

omit [DecidableEq I] in
lemma statistic_eq (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (x : W → Vec I)
    (M : V → Matrix I I ℝ) (f : V → ℝ) :
    Quad.statistic μ ν L x M f = ν.mean (fun y => f y * (-⟪answer μ L x y,M y⟫)) := by
  rw [Quad.statistic,μ.mean_comm ν (fun i y => L i y * (f y * ⟪x i,M y * x i⟫))]
  simp only [answer_pair,← Weights.mean_scale,mul_left_comm (L _ _) (f _)]

lemma Pass.distance (hc : 0 < c) (he : 0 < η)
    (h : Pass μ ν L x c η⁻¹ (η/(1+η)) δ) (T : ∀ y, Cut (answer μ L x y) c) :
    ν.mean (fun y => ‖answer μ L x y - (T y).P‖) ≤ η*c + (1+η)*δ := by
  have hu := h (fun y => (T y).shape hc he) (fun y => (T y).safe hc he)
    (fun y => (T y).flag η) (fun y => (T y).flag_mem η)
  rw [statistic_eq] at hu
  have hv := ν.mean_mono fun y => (T y).detect hc he
  rw [Weights.mean_sub,Weights.mean_const,Weights.mean_scale,Weights.mean_sub,
    Weights.mean_scale] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+η)]

end Normal
end Subthree.Ent
