import Subthree.LikelihoodExtension

/-! Express the squared complex modulus in the real Gaussian exponential integral. -/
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

lemma linearLog_real (x s : ℝ) (z : ℂ) :
    2 * (linearLog x s z).re = (2*z.re)*x - (z^2).re*s := by
  rw [linearLog]
  simp only [Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.normSq_apply,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  ring

lemma modeLog_part (y : ℝ) (z : ℂ) :
    2 * (modeLog y z).re = (realOffset z + realShift z*y^2)/2 := by
  rw [modeLog,realOffset,realShift,← Complex.ofReal_pow]
  simp only [Complex.div_re,Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.normSq_apply,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num,Complex.log_re]
  ring

lemma Sample.extension_modulus (w : X.Ω) (z : ℂ) :
    ‖X.extension w z‖^2 =
      exp (-(z^2).re * ‖X.v‖^2) *
        exp (X.exponent (2*z.re) (fun i => realShift (z*X.a i))
          (fun i => realOffset (z*X.a i)) w) := by
  rw [extension,← Complex.exp_add,Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  rw [Complex.add_re,Nat.cast_ofNat,mul_add,linearLog_real,covLog,Complex.re_sum,mul_sum,exponent]
  simp only [modeLog_part]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
