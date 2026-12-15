import Subthree.LikelihoodClipTail

/-! The target approximation is a uniform mean square estimate for the scalar likelihood polynomials before clipping. -/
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
variable {y N K : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F G H : Ω → ℝ}

lemma loss_pointwise (hN : 0 < N) (hy : 0 ≤ y) (K x : ℝ) :
    cappedError N K x ≤ 2*(x-y)^2 + 2*((N^2)⁻¹*y^4) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (clip_nearest (clipped_mem hN.le y) x) 2
  rw [sq_abs,sq_abs] at hh
  apply ((cappedError_le _ _ _).trans hh).trans
  nlinarith only [sq_nonneg (clipped N y - y + (x-y)),clip_tail_exact hN hy]

def Sample.polynomial (t : ℝ) (n : ℕ) :=
  X.eval (fun s τ u => truncation s τ u t n)

def SquaredApprox (L t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ X : Sample, X.inUnit → ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
    Upper X.law (fun w => (X.polynomial t n w - X.density t w)^2) ε

lemma Sample.trial_integrable (hφ : BoundedTest φ) (t : ℝ) (n : ℕ) :
    Integrable (fun w => φ (X.polynomial t n w)) X.law :=
  (Poly.truncated t n).bounded_integrable X.v X.matrix hφ

lemma cutoff_exists (D : ℝ) (he : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧ (N^2)⁻¹ * D ≤ ε := by
  let N := max 1 (D/ε)
  have hn : 1 ≤ N := le_max_left _ _
  have hh := zero_lt_one.trans_le hn
  refine ⟨N,hn,?_⟩
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm]
  have ht := (div_le_iff₀ he).mp (show D/ε ≤ N from le_max_right _ _)
  exact ht.trans (mul_le_mul_of_nonneg_right (by nlinarith) he.le)

end Chaos

end Subthree.Frob.Residual.Retain
