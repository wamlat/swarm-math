import Subthree.RunTypicalAverage

/-! Evaluate a bounded test on a Gaussian truncation at one sample. The upper bound is uniform in the sample and the degree. -/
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

def Sample.trial (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) :=
  gaussianMean (fun s τ u => φ (truncation s τ u t n)) X.v X.matrix

lemma BoundedTest.trial_bound (hφ : BoundedTest φ) (t : ℝ) (n : ℕ) :
    ∃ K : ℝ, ∀ X : Sample, X.trial t n φ ≤ K := by
  obtain ⟨K,hK⟩ := hφ.2
  refine ⟨K,fun X => ?_⟩
  have hi := (Poly.truncated t n).bounded_integrable X.v X.matrix hφ
  exact (integral_mono hi (integrable_const K)
    (fun _ => (le_abs_self _).trans (hK _))).trans_eq (HasMean.const _ _).value

end Chaos

end Subthree.Frob.Residual.Retain
