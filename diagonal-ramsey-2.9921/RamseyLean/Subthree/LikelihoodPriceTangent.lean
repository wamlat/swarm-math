import Subthree.LikelihoodSelectionPrice

/-! A supporting line for the logarithmic price and the exact geometric remainder after truncating its slope. -/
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

lemma slope_nonneg (ht : 0 ≤ t) (ha : 0 ≤ a) (p : ℕ) : 0 ≤ priceSlope t p a :=
  sum_nonneg fun i _ => by unfold priceWeight; positivity

lemma slope_geom (t a : ℝ) (p : ℕ) :
    2 * priceSlope t p a * (1 - t*a) = t^2 * a * (1-(t*a)^p) := by
  induction p with
  | zero => simp [priceSlope]
  | succ p ih =>
    rw [priceSlope,sum_range_succ,priceWeight]
    rw [priceSlope] at ih
    rw [mul_pow] at ih
    rw [mul_pow]
    linear_combination ih

lemma price_tangent (ha : a < 1) (hb : b < 1) :
    (1-a)*(Regular.f a - Regular.f b) ≤ a*(a-b) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have hu := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at hu
  have hv := mul_le_mul_of_nonneg_left hu h₁.le
  rw [mul_sub _ _ 1,mul_div_cancel₀ _ h₁.ne',mul_one] at hv
  unfold Regular.f
  linarith only [hv]

end Chaos

end Subthree.Frob.Residual.Retain
