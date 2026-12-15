import Subthree.LikelihoodMomentFormula

/-! A common moment bound depends only on the exponent, the tilt and the uniform Euclidean size bound. -/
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

def densityLimit (t L : ℝ) (k : ℕ) :=
  exp ((((k:ℝ)*t)^2 + ((k:ℝ)/(1-t))^2) * L^2 / 2)

lemma densityLimit_pos (t L : ℝ) (k : ℕ) : 0 < densityLimit t L k := exp_pos _

theorem Sample.density_bound (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1)
    (hv : ‖X.v‖ ≤ L) (hh : ‖X.matrix‖ ≤ L) (k : ℕ) :
    Upper X.law (fun w => (X.density t w)^k) (densityLimit t L k) := by
  apply Upper.of_mean (X.density_moment hx ht hu k)
  apply Real.exp_le_exp.mpr
  have hs := sum_le_sum (s := univ) (fun i _ => moment_fee ht hu (hx i) k)
  rw [← mul_sum,← X.q.norm_sq] at hs
  have hm := hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _))
  rw [logMoment,← Finset.sum_div]
  linarith only [hm,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (sq_nonneg ((k:ℝ)*t)),show 0 ≤ (k:ℝ)*t^2*‖X.v‖^2 by positivity]

end Chaos

end Subthree.Frob.Residual.Retain
