import Subthree.LikelihoodHermiteSeries

/-! Matching the analytic likelihood with the graph coefficients and closing the uniform estimate. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}
open scoped NNReal
variable {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}
variable {F G : ℂ → ℂ} {a' b' : ℂ}

theorem taylor_matching : TaylorMatching := by
  intro X hx w n
  change taylor (fun z => linearExp (X.linearValue w) (‖X.v‖^2) z *
    Complex.exp (X.covLog w z)) n = _
  rw [taylor_product (linear_analytic _ _) (X.cov_analytic w hx),degreeCoeff,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [linear_coeff,X.cov_coeff w hx,likelihoodCoeff,Complex.ofReal_mul]
  rfl

theorem uniform_gaussian : UniformGaussian := taylor_matching.uniform

end Chaos

end Subthree.Frob.Residual.Retain
