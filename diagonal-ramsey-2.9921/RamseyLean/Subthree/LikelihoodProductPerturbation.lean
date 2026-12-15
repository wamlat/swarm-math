import Subthree.LikelihoodStableReading

/-! A fourth moment controls the cost of multiplying a small first moment error by another polynomial observation. -/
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

lemma product_step (hd : 0 < δ) (x y z : ℝ) :
    |x-y| * |z| ≤ δ * (x^2 + y^2 + (z^2)^2) + δ⁻¹ * |x-y| := by
  rcases le_total |z| δ⁻¹ with hz|hz
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  apply le_add_of_le_of_nonneg _ (by positivity)
  have h : 1 ≤ δ * |z| := by
    simpa only [mul_inv_cancel₀ hd.ne'] using mul_le_mul_of_nonneg_left hz hd.le
  have ht : |x-y| * z^2 ≤ x^2 + y^2 + (z^2)^2 := by
    nlinarith only [sq_nonneg (|x-y| - z^2),sq_abs (x-y),sq_nonneg (x+y),sq_nonneg (z^2)]
  apply (le_mul_of_one_le_left (by positivity) h).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hd.le)
  exact le_of_eq (by rw [← sq_abs z]; ring)

lemma perturb_factor {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Ω → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (h₁ : Upper μ (fun w => x w ^ 2) b) (h₂ : Upper μ (fun w => y w ^ 2) b)
    (h₃ : Upper μ (fun w => (z w ^ 2)^2) c)
    (hd : 0 < δ) (h₄ : Upper μ (fun w => |x w - y w|) ε) :
    Upper μ (fun w => |x w - y w| * |z w|) (δ*(b+b+c) + δ⁻¹ * ε) := by
  apply ((((h₁.add h₂).add h₃).scale hd.le).add (h₄.scale (inv_pos.mpr hd).le)).mono
    (by fun_prop) (fun _ => by positivity)
  exact fun _ => product_step hd _ _ _

end Chaos

end Subthree.Frob.Residual.Retain
