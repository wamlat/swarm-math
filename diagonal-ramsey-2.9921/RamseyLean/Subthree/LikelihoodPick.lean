import Subthree.LikelihoodDirectionalMeans
import Subthree.FrameMoments

/-! A bounded random selector on a sample, with mass and normalized coordinate responses. -/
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
variable {X} {w : X.Ω → ℝ}

structure Pick (X : Sample) (d : ℝ) where
  H : X.Ω → ℝ
  meas : Measurable H
  bound : ∀ w, H w ∈ Set.Icc (0:ℝ) 1
  mass : HasMean X.law H d

variable (D : Pick X d)

def Pick.pairing (f : X.Ω → ℝ) := (∫ w, D.H w * f w ∂X.law) / d

def Pick.theta (i : X.I) := D.pairing (X.centered i)

def Pick.bias (z : X.J → ℝ) := D.pairing (X.linear z)

lemma Pick.mul_finite {f : X.Ω → ℝ} (hf : Integrable f X.law) :
    Integrable (fun w => D.H w * f w) X.law := by
  apply hf.mono (D.meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with w
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (D.bound w).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (D.bound w).2

lemma Pick.mul_mean (hd : 0 < d) {f : X.Ω → ℝ} (hf : Integrable f X.law) :
    HasMean X.law (fun w => D.H w * f w) (d*D.pairing f) :=
  ⟨D.mul_finite hf,(mul_div_cancel₀ _ hd.ne').symm⟩

lemma Pick.coordinate (hd : 0 < d) (i : X.I) :
    HasMean X.law (fun w => D.H w * X.centered i w) (d*D.theta i) :=
  D.mul_mean hd (X.centered_mean i).finite

lemma Pick.direction (hd : 0 < d) (z : X.J → ℝ) :
    HasMean X.law (fun w => D.H w * X.linear z w) (d*D.bias z) :=
  D.mul_mean hd (X.linear_mean z).finite

end Chaos

end Subthree.Frob.Residual.Retain
