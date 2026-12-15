import Subthree.LikelihoodModeDerivative

/-! Summing the derivatives of the log density over the eigenbasis. -/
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

def Sample.covSlope (w : X.Ω) (z : ℂ) := ∑ i, modeSlope (X.a i) (X.rotate w i) z

lemma Sample.covSlope_analytic (w : X.Ω) : AnalyticAt ℂ (X.covSlope w) 0 :=
  Finset.analyticAt_fun_sum _ (fun _ _ => modeSlope_analytic _ _)

lemma Sample.cov_derivative (w : X.Ω) (hx : X.inUnit) (hz : ‖z‖ < 1) :
    HasDerivAt (X.covLog w) (X.covSlope w z) z := by
  unfold covLog covSlope
  apply HasDerivAt.fun_sum
  intro i _
  exact mode_derivative _ _ (unit_product hz (hx i))

lemma Sample.cov_analytic (w : X.Ω) (hx : X.inUnit) :
    AnalyticAt ℂ (fun z => Complex.exp (X.covLog w z)) 0 := by
  have hh : DifferentiableOn ℂ (X.covLog w) (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (X.cov_regular w hx hz).differentiableWithinAt
  exact (hh.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)).cexp

lemma Sample.cov_slope_identity (w : X.Ω) (n : ℕ) :
    slope (fun k => reading X.v X.matrix w (k+1)) (powerTrace X.matrix) n =
      ∑ i, X.a i^(n+1) * (((n:ℝ)+1)*(X.rotate w i)^2 - 1) := by
  rw [slope,reading,Sample.matrix,← X.q.poly_power,center_axes,centeredSquares,
    powerTrace,← X.q.poly_power,X.q.trace,mul_sum,mul_sum,← sum_add_distrib]
  unfold Sample.rotate
  apply sum_congr rfl
  intro i _
  ring

end Chaos

end Subthree.Frob.Residual.Retain
