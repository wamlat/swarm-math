import Subthree.LikelihoodDiskBound

/-! On each strictly interior closed disk the complex extension is holomorphic. Its circle integrand is jointly measurable. -/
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

lemma mode_regular (y : ℝ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ (modeLog y) z := by
  have hn := disk_ne hz
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl (right_plane hz))
  unfold modeLog
  fun_prop (disch := assumption)

lemma Sample.cov_regular (w : X.Ω) (hx : X.inUnit) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (X.covLog w) z := by
  unfold covLog
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mode_regular (X.rotate w i) (unit_product hz (hx i))).comp z
    (show DifferentiableAt ℂ (fun z : ℂ => z*(X.a i:ℂ)) z by fun_prop)

lemma Sample.extension_regular (w : X.Ω) (hx : X.inUnit) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (X.extension w) z :=
  (show DifferentiableAt ℂ (linearLog (X.linearValue w) (‖X.v‖^2)) z by
    unfold linearLog; fun_prop).cexp.mul (X.cov_regular w hx hz).cexp

lemma Sample.extension_closed (w : X.Ω) (hx : X.inUnit) (hr : R < 1) :
    DifferentiableOn ℂ (X.extension w) (Metric.closedBall 0 R) := by
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  exact (X.extension_regular w hx (hz.trans_lt hr)).differentiableWithinAt

lemma Sample.extension_circle (w : X.Ω) (hx : X.inUnit) (hr : 0 ≤ R) (hu : R < 1) :
    Continuous (fun θ => ‖X.extension w (circleMap 0 R θ)‖) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have he : ‖circleMap 0 R θ‖ < 1 := by rwa [norm_circleMap_zero,abs_of_nonneg hr]
  exact ((X.extension_regular w hx he).continuousAt.comp (continuous_circleMap _ _).continuousAt).norm

end Chaos

end Subthree.Frob.Residual.Retain
