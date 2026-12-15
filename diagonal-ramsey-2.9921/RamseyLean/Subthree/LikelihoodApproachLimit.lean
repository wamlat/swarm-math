import Subthree.LikelihoodStableExpectation

/-! Gaussian expectations of bounded continuous transforms and positive parts vary continuously under spectral clipping. -/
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

theorem Approaches.expect_stable (hf : Approaches L f) (h : ClampLimit l L)
    (hi : ∀ X : Sample, Integrable (X.eval f) X.law) (he : 0 < ε) :
    ∀ᶠ X in l, |X.expect f - X.capped.expect f| ≤ ε := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨g,e,hg,hb,ha⟩ := hf _ hd
  have ht (Y : Sample) (hv : ‖Y.v‖ ≤ L) (hy : ‖Y.matrix‖ ≤ L) :
      |Y.expect f - Y.expect g| ≤ ε/3 :=
    Y.expect_approx (hi Y) (hg.standard_integrable h.nonneg hv hy Y.symm)
      (hb.2 _ _ hv hy Y.symm) (fun w => ha _ _ (reading Y.v Y.matrix w) (in_box hv hy))
  filter_upwards [h.size,hg.expect_stable h hd] with X hx hy
  have hh := ht X.capped hx.1 (X.capped_size.trans hx.2)
  rw [abs_sub_comm] at hh
  apply (abs_sub_le _ (X.expect g) _).trans
  have hu := (abs_sub_le _ _ _).trans (add_le_add hy hh)
  linarith only [hu,ht X hx.1 hx.2]

lemma Poly.eval_integrable (hf : Poly f) (X : Sample) : Integrable (X.eval f) X.law := by
  have h₁ := norm_nonneg X.v
  have h₂ := norm_nonneg X.matrix
  exact hf.standard_integrable (add_nonneg h₁ h₂)
    (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁) X.symm

theorem Poly.positive_stable (hf : Poly f) (h : ClampLimit l L) (he : 0 < ε) :
    ∀ᶠ X in l, |X.expect (fun s τ u => max 0 (f s τ u)) -
      X.capped.expect (fun s τ u => max 0 (f s τ u))| ≤ ε :=
  (hf.positive_approx h.nonneg).expect_stable h
    (fun X => (integrable_zero _ ℝ _).sup (hf.eval_integrable X)) he

theorem ClampLimit.trial_stable (h : ClampLimit l L) (t : ℝ) (n : ℕ)
    (hφ : BoundedTest φ) (he : 0 < ε) :
    ∀ᶠ X in l, |X.trial t n φ - X.capped.trial t n φ| ≤ ε :=
  ((Poly.truncated t n).bounded_approx h.nonneg hφ).expect_stable h
    (fun X => (Poly.truncated t n).bounded_integrable X.v X.matrix hφ) he

end Chaos

end Subthree.Frob.Residual.Retain
