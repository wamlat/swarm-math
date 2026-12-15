import Subthree.LikelihoodDiskRegular

/-! Measurability of the squared modulus in both the sample and the angle. -/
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

lemma Sample.extension_circle_meas (R : ℝ) :
    Measurable (fun p : X.Ω × ℝ => ‖X.extension p.1 (circleMap 0 R p.2)‖^2) := by
  have hl : Measurable (fun p : X.Ω × ℝ => X.linearValue p.1) :=
    (reading_continuous X.v X.matrix 0).measurable.comp measurable_fst
  have hr (i : X.I) : Measurable (fun p : X.Ω × ℝ => X.rotate p.1 i) :=
    (X.rotate_meas i).comp measurable_fst
  have hc : Measurable (fun p : X.Ω × ℝ => circleMap 0 R p.2) :=
    (continuous_circleMap _ _).measurable.comp measurable_snd
  unfold extension linearLog covLog modeLog
  fun_prop

end Chaos

end Subthree.Frob.Residual.Retain
