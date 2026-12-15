import Subthree.LikelihoodFactor

/-! An explicit formula in the original linear measurement and the rotated squares. -/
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

def Sample.linearValue (w : X.Ω) := reading X.v X.matrix w 0

lemma Sample.translation_pair (t : ℝ) (w : X.Ω) :
    slide (X.translation t) (X.turnAll w) =
      exp (t*X.linearValue w - t^2 * ‖X.v‖^2/2) := by
  rw [linearValue,reading,real_inner_comm,entries]
  simp only [slide,Fintype.sum_sum_type,translation,turnAll,Sum.elim_inl,Sum.elim_inr,
    zero_mul,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add,mul_pow,← mul_sum,
    mul_assoc,squares]
  rfl

lemma Sample.factor_eq (t : ℝ) (b : X.I → ℝ) (w : X.Ω) :
    X.factor t b w = exp (t*X.linearValue w - t^2 * ‖X.v‖^2/2) *
      ∏ i, Rescale.weight (b i) (X.rotate w i) := by
  have hw (x : ℝ) : Rescale.weight 1 x = 1 := by simp [Rescale.weight]
  rw [factor,X.translation_pair]
  simp only [stretch,Fintype.prod_sum_type,scales,turnAll,
    Sum.elim_inl,Sum.elim_inr,hw,prod_const_one,mul_one]

lemma Sample.factor_pos (t : ℝ) {b : X.I → ℝ} (hb : ∀ i, 0 < b i) (w : X.Ω) :
    0 < X.factor t b w := by
  rw [X.factor_eq]
  exact mul_pos (exp_pos _) (prod_pos fun i _ => weight_pos (hb i) _)

lemma Sample.factor_meas (t : ℝ) (b : X.I → ℝ) : Measurable (X.factor t b) :=
  ((slide_meas _).comp X.turnAll_meas).mul ((stretch_meas _).comp X.turnAll_meas)

end Chaos

end Subthree.Frob.Residual.Retain
