import Subthree.LikelihoodStablePoly

/-! A polynomial envelope transfers continuity of the Gaussian means to an integrable test with controlled approximation error. -/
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

abbrev Sample.expect (f : ScalarTest) := gaussianMean f X.v X.matrix

lemma Sample.expect_difference (hi : Integrable (X.eval f) X.law)
    (hj : Integrable (X.capped.eval f) X.law) (hh : Upper X.law (X.change f) ε) :
    |X.expect f - X.capped.expect f| ≤ ε := by
  change |(∫ w, X.eval f w ∂X.law) - (∫ w, X.capped.eval f w ∂X.law)| ≤ ε
  rw [← integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans hh.2

lemma Sample.expect_approx (hi : Integrable (X.eval f) X.law)
    (hj : Integrable (X.eval g) X.law) (hh : Upper X.law (X.eval e) ε)
    (ha : ∀ w, |X.eval f w - X.eval g w| ≤ X.eval e w) :
    |X.expect f - X.expect g| ≤ ε := by
  change |(∫ w, X.eval f w ∂X.law) - (∫ w, X.eval g w ∂X.law)| ≤ ε
  rw [← integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (hi.sub hj).abs hh.1 ha).trans hh.2)

lemma Poly.expect_stable (hf : Poly f) (h : ClampLimit l L) (he : 0 < ε) :
    ∀ᶠ X in l, |X.expect f - X.capped.expect f| ≤ ε := by
  filter_upwards [h.size,(hf.stable h).2 _ he] with X hx hu
  exact X.expect_difference (hf.standard_integrable h.nonneg hx.1 hx.2 X.symm)
    (hf.standard_integrable (v := X.capped.v) h.nonneg hx.1
      (X.capped_size.trans hx.2) X.capped.symm) hu

end Chaos

end Subthree.Frob.Residual.Retain
