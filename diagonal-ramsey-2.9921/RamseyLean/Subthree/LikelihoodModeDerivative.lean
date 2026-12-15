import Subthree.LikelihoodTaylorResolvent

/-! Differentiate the logarithm of a single covariance factor within the disk. -/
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

def modeSlope (a : ℂ) (y : ℝ) (z : ℂ) :=
  (a/2) * resolvent a z - (a*(y:ℂ)^2/2) * (resolvent a z * resolvent a z)

lemma modeSlope_analytic (a : ℂ) (y : ℝ) : AnalyticAt ℂ (modeSlope a y) 0 := by
  have ha := resolvent_analytic a
  exact (analyticAt_const.mul ha).sub (analyticAt_const.mul (ha.mul ha))

lemma modeSlope_coeff (a : ℂ) (y : ℝ) (n : ℕ) :
    taylor (modeSlope a y) n =
      (-1/2:ℂ)*(a^(n+1)*(((n:ℂ)+1)*(y:ℂ)^2 - 1)) := by
  have ha := resolvent_analytic a
  have hb : AnalyticAt ℂ (fun z => resolvent a z * resolvent a z) 0 := ha.mul ha
  have h₁ : AnalyticAt ℂ (fun z => a/2 * resolvent a z) 0 := analyticAt_const.mul ha
  have h₂ : AnalyticAt ℂ (fun z => (a*(y:ℂ)^2/2)*(resolvent a z * resolvent a z)) 0 :=
    analyticAt_const.mul hb
  unfold modeSlope
  rw [taylor_sub h₁ h₂,taylor_scale ha,taylor_scale hb,resolvent_coeff,resolvent_square]
  ring

lemma mode_derivative (a : ℂ) (y : ℝ) (hz : ‖z*a‖ < 1) :
    HasDerivAt (fun z => modeLog y (z*a)) (modeSlope a y z) z := by
  have he := disk_ne hz
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl (right_plane hz))
  have h₁ := (hasDerivAt_id' z).mul_const a
  have h₂ := h₁.const_sub (1:ℂ)
  have hh := ((h₂.clog hs).neg.add
    ((h₁.neg.div h₂ he).mul_const ((y:ℂ)^2))).div_const (2:ℂ)
  convert hh using 1
  · rfl
  unfold modeSlope resolvent
  simp only [Pi.neg_apply]
  field_simp [he]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
