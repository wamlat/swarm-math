import Subthree.LikelihoodMomentFee

/-! All nonnegative integer powers of the exact likelihood have finite Gaussian expectation with a closed formula. -/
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

def Sample.logMoment (t : ℝ) (k : ℕ) :=
  -(k:ℝ)*t^2 * ‖X.v‖^2/2 + (((k:ℝ)*t)^2 * ‖X.v‖^2/2 +
    ∑ i, ((k:ℝ)*offset (t*X.a i) - log (1-(k:ℝ)*penalty (t*X.a i)))/2)

theorem Sample.density_moment (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (k : ℕ) :
    HasMean X.law (fun w => (X.density t w)^k) (exp (X.logMoment t k)) := by
  let a := fun i => (k:ℝ)*penalty (t*X.a i)
  have ha (i) : a i < 1 := (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k)
    (penalty_nn (mul_nonneg ht (hx i).1) (X.range_mul hx ht hu i))).trans_lt zero_lt_one
  have hh := X.exponent_mean ((k:ℝ)*t) ha (fun i => (k:ℝ)*offset (t*X.a i))
  exact (hh.scale (exp (-(k:ℝ)*t^2 * ‖X.v‖^2/2))).congr
    (fun w => (X.density_power hx ht hu k w).symm) (Real.exp_add _ _).symm

end Chaos

end Subthree.Frob.Residual.Retain
