import Subthree.LikelihoodSubframe

/-! Expand the finite price score and its target in the eigenbasis, using the same weights on the quadratic coordinates. -/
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
variable {z : X.J → ℝ} {s₀ : ℝ}

lemma Sample.price_eval (t c : ℝ) (p : ℕ) {z : X.J → ℝ}
    (hz : ∀ j, ‖X.v‖ * z j = X.v j ()) (w : X.Ω) :
    X.eval (priceTest t p c) w = c + t^2 * ‖X.v‖ * X.linear z w +
      ∑ i, priceSlope t p (X.a i) * X.centered i w := by
  rw [eval,standardTest,priceTest,X.linear_reading hz,← mul_assoc]
  congr 1
  simp only [X.quadratic_reading,priceSlope,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma Sample.price_target (t : ℝ) (p : ℕ) :
    priceParameter t p X.params = t^2 * ‖X.v‖^2 +
      ∑ i, priceSlope t p (X.a i) * X.a i := by
  rw [priceParameter,params,parameters]
  congr 1
  simp only [parameters,powerTrace,Sample.matrix,← X.q.poly_power,X.q.trace,
    priceSlope,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [pow_succ _ (k+1)]

end Chaos

end Subthree.Frob.Residual.Retain
