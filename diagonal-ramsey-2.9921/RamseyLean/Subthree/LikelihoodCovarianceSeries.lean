import Subthree.LikelihoodCovarianceSlope

/-! The covariance factor has the Wick recursion in every degree. -/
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

lemma Sample.covSlope_coeff (w : X.Ω) (n : ℕ) :
    taylor (X.covSlope w) n = (-1/2:ℂ) *
      (slope (fun k => reading X.v X.matrix w (k+1)) (powerTrace X.matrix) n : ℂ) := by
  unfold covSlope
  rw [taylor_sum (G := fun i => modeSlope (X.a i) (X.rotate w i))
    (fun _ => modeSlope_analytic _ _),X.cov_slope_identity]
  push_cast
  simp only [modeSlope_coeff,mul_sum]

lemma Sample.cov_recursion (w : X.Ω) (hx : X.inUnit) (n : ℕ) :
    (n+1:ℂ)*taylor (fun z => Complex.exp (X.covLog w z)) (n+1) =
      ∑ i ∈ range (n+1), taylor (X.covSlope w) i *
        taylor (fun z => Complex.exp (X.covLog w z)) (n-i) := by
  have he : deriv (fun z => Complex.exp (X.covLog w z)) =ᶠ[𝓝 (0:ℂ)]
      fun z => X.covSlope w z * Complex.exp (X.covLog w z) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (X.cov_derivative w hx hz).cexp.deriv.trans (mul_comm _ _)
  rw [taylor_derivative,taylor_congr he,taylor_product (X.covSlope_analytic w) (X.cov_analytic w hx)]

lemma Sample.cov_coeff (w : X.Ω) (hx : X.inUnit) (n : ℕ) :
    taylor (fun z => Complex.exp (X.covLog w z)) n =
      (covarianceCoeff (fun k => reading X.v X.matrix w (k+1)) (powerTrace X.matrix) n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [taylor_zero,covLog,modeLog,covarianceCoeff]
    | succ n =>
      rw [covarianceCoeff]
      push_cast
      apply (eq_div_iff (by exact_mod_cast n.succ_ne_zero : (n:ℂ)+1 ≠ 0)).mpr
      rw [mul_comm,X.cov_recursion w hx,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [X.covSlope_coeff,ih (n-i) (by omega),mul_assoc]

end Chaos

end Subthree.Frob.Residual.Retain
