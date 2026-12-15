import Subthree.LikelihoodGaussianExponent

/-! Write the log likelihood as a sum of linear and quadratic coordinates with explicit offsets. -/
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

def penalty (x : ℝ) := -x/(1-x)
def offset (x : ℝ) := -log (1-x)

lemma penalty_nn (hx : 0 ≤ x) (hu : x < 1) : penalty x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (sub_pos.mpr hu).le

lemma spread_exponent (hx : x < 1) (y : ℝ) :
    Rescale.weight (√(1-x)) y = exp ((offset x + penalty x*y^2)/2) := by
  have he := sub_pos.mpr hx
  rw [Rescale.weight,Real.sq_sqrt he.le,← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr he)),
    Real.log_inv,Real.log_sqrt he.le,← Real.exp_add,offset,penalty]
  congr 1
  field_simp
  ring

lemma Sample.density_exp (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (w : X.Ω) :
    X.density t w = exp (X.exponent t (fun i => penalty (t*X.a i))
      (fun i => offset (t*X.a i)) w - t^2 * ‖X.v‖^2/2) := by
  rw [density,X.factor_eq]
  simp only [spread,spread_exponent (X.range_mul hx ht hu _)]
  rw [← Real.exp_sum,← Real.exp_add,exponent]
  congr 1
  ring

lemma Sample.density_power (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (k : ℕ) (w : X.Ω) :
    (X.density t w)^k = exp (-(k:ℝ)*t^2 * ‖X.v‖^2/2) *
      exp (X.exponent ((k:ℝ)*t) (fun i => (k:ℝ)*penalty (t*X.a i))
        (fun i => (k:ℝ)*offset (t*X.a i)) w) := by
  rw [X.density_exp hx ht hu,← Real.exp_nat_mul,← Real.exp_add,exponent,exponent]
  congr 1
  simp only [mul_sub,mul_add,mul_sum,mul_div_assoc',mul_assoc]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
