import Subthree.LikelihoodExactDensity

/-! Exponential integrals of a linear term and a sum of diagonal Gaussian squares, including arbitrary constant offsets. -/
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

def Sample.exponent (r : ℝ) (a b : X.I → ℝ) (w : X.Ω) :=
  r * X.linearValue w + ∑ i, (b i + a i * (X.rotate w i)^2)/2

lemma weight_exponent (hx : x < 1) (y : ℝ) :
    Rescale.weight (width x) y = exp ((log (1-x) + x*y^2)/2) := by
  have he := sub_pos.mpr hx
  rw [Rescale.weight,width,inv_inv,inv_pow,Real.sq_sqrt he.le,inv_inv,
    ← Real.exp_log (Real.sqrt_pos.mpr he),Real.log_sqrt he.le,← Real.exp_add]
  congr 1
  ring

lemma Sample.exponent_expand (r : ℝ) {a : X.I → ℝ} (ha : ∀ i, a i < 1) (b : X.I → ℝ)
    (w : X.Ω) :
    exp (X.exponent r a b w) =
      exp (r^2 * ‖X.v‖^2/2 + ∑ i, (b i - log (1-a i))/2) *
        X.factor r (fun i => width (a i)) w := by
  rw [X.factor_eq]
  simp_rw [weight_exponent (ha _)]
  rw [← Real.exp_sum,← Real.exp_add,← Real.exp_add,exponent]
  congr 1
  have he : (∑ i, (b i + a i * (X.rotate w i)^2)/2) =
      (∑ i, (b i - log (1-a i))/2) +
      ∑ i, (log (1-a i) + a i * (X.rotate w i)^2)/2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

theorem Sample.exponent_mean (r : ℝ) {a : X.I → ℝ} (ha : ∀ i, a i < 1) (b : X.I → ℝ) :
    HasMean X.law (fun w => exp (X.exponent r a b w))
      (exp (r^2 * ‖X.v‖^2/2 + ∑ i, (b i - log (1-a i))/2)) := by
  have hh := (X.factor_cost r (fun i => width_pos (ha i))).mass
  exact (hh.scale _).congr (fun w => (X.exponent_expand r ha b w).symm) (mul_one _)

end Chaos

end Subthree.Frob.Residual.Retain
