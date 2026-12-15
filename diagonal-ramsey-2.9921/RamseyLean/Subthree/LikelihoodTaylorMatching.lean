import Subthree.LikelihoodCircleMeasurable

/-! Isolate the formal coefficient identity needed to match the scalar graph polynomials with the analytic Taylor expansion. -/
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

def TaylorMatching :=
  ∀ X : Sample, X.inUnit → ∀ w : X.Ω, ∀ n : ℕ,
    taylor (X.extension w) n =
      (degreeCoeff (‖X.v‖^2) (powerTrace X.matrix) (reading X.v X.matrix w) n : ℂ)

lemma TaylorMatching.partial (h : TaylorMatching) (X : Sample) (hx : X.inUnit)
    (w : X.Ω) (t : ℝ) (n : ℕ) :
    partialTaylor (X.extension w) t n = (X.polynomial t n w : ℂ) := by
  simp only [partialTaylor,h X hx,Sample.polynomial,Sample.eval,standardTest,truncation]
  push_cast
  rfl

lemma TaylorMatching.remainder (h : TaylorMatching) (X : Sample) (hx : X.inUnit)
    (ht : 0 ≤ t) (hu : t < 1) (w : X.Ω) (n : ℕ) :
    (X.polynomial t n w - X.density t w)^2 =
      ‖X.extension w t - partialTaylor (X.extension w) t n‖^2 := by
  rw [X.extension_real hx ht hu,h.partial X hx,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sub_sq_comm]

end Chaos

end Subthree.Frob.Residual.Retain
