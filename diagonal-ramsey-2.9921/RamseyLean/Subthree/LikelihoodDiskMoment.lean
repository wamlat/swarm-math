import Subthree.LikelihoodModulus

/-! The exact Gaussian second moment at a complex argument depends only on its distance from the origin. -/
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

lemma unit_product (hz : ‖z‖ < 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ‖z*(a:ℂ)‖ < 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha.2).trans_lt hz

def Sample.diskValue (R : ℝ) :=
  R^2*‖X.v‖^2 + ∑ i, -log (1-(R*X.a i)^2)/2

lemma disk_linear (z : ℂ) (s : ℝ) :
    -(z^2).re * s + (2*z.re)^2 * s/2 = ‖z‖^2*s := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two z,Complex.mul_re]
  ring

theorem Sample.disk_moment (hx : X.inUnit) (hz : ‖z‖ < 1) :
    HasMean X.law (fun w => ‖X.extension w z‖^2) (exp (X.diskValue ‖z‖)) := by
  have hu (i : X.I) := unit_product hz (hx i)
  have hh := X.exponent_mean (2*z.re) (fun i => realShift_lt (hu i))
    (fun i => realOffset (z*X.a i))
  apply (hh.scale (exp (-(z^2).re * ‖X.v‖^2))).congr
    (fun w => (X.extension_modulus w z).symm)
  rw [← Real.exp_add,← add_assoc,disk_linear,diskValue]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [offset_identity (hu i),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx i).1]

end Chaos

end Subthree.Frob.Residual.Retain
