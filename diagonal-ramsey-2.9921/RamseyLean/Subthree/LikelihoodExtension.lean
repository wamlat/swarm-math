import Subthree.LikelihoodDiskIdentity

/-! Complexify the likelihood as a product of linear and covariance factors analytic near the closed integration disk. -/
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

def linearLog (x s : ℝ) (z : ℂ) := z*x - z^2*s/2

def modeLog (y : ℝ) (z : ℂ) :=
  (-Complex.log (1-z) + (-z/(1-z))*(y:ℂ)^2)/2

def Sample.covLog (w : X.Ω) (z : ℂ) :=
  ∑ i, modeLog (X.rotate w i) (z*(X.a i:ℂ))

def Sample.extension (w : X.Ω) (z : ℂ) :=
  Complex.exp (linearLog (X.linearValue w) (‖X.v‖^2) z) *
    Complex.exp (X.covLog w z)

lemma modeLog_real (hx : x < 1) (y : ℝ) :
    modeLog y x = (((offset x + penalty x*y^2)/2 : ℝ) : ℂ) := by
  unfold modeLog offset penalty
  rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_log (sub_pos.mpr hx).le]
  push_cast
  rfl

lemma Sample.extension_real (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (w : X.Ω) :
    X.extension w t = (X.density t w : ℂ) := by
  rw [X.density_exp hx ht hu,extension,← Complex.exp_add,Complex.ofReal_exp]
  congr 1
  rw [exponent,covLog,linearLog]
  simp_rw [← Complex.ofReal_mul,modeLog_real (X.range_mul hx ht hu _)]
  push_cast
  ring

end Chaos

end Subthree.Frob.Residual.Retain
