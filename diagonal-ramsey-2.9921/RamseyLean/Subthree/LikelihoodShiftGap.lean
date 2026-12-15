import Subthree.RunPriceDirection

/-! The variation of both Gaussian test means under an additive shift is bounded by the variation of that shift. -/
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

lemma Sample.mean_shift (hf : Poly f) (hg : Poly g)
    (hh : ∀ s τ u, f s τ u ≤ g s τ u + δ) :
    X.expect f ≤ X.expect g + δ := by
  have hi := hf.eval_integrable X
  have hj := hg.eval_integrable X
  exact (HasMean.mono (γ := X.law) (f := X.eval f) ⟨hi,rfl⟩
    ((HasMean.mk hj rfl).add (HasMean.const X.law δ)) fun w =>
    hh _ _ (reading X.v X.matrix w))

lemma Sample.positive_shift (hf : Poly f) (hg : Poly g) (hd : 0 ≤ δ)
    (hh : ∀ s τ u, f s τ u ≤ g s τ u + δ) :
    X.expect (fun s τ u => max 0 (f s τ u)) ≤
      X.expect (fun s τ u => max 0 (g s τ u)) + δ := by
  have hi : Integrable (fun w => max 0 (X.eval f w)) X.law :=
    (integrable_zero _ ℝ _).sup (hf.eval_integrable X)
  have hj : Integrable (fun w => max 0 (X.eval g w)) X.law :=
    (integrable_zero _ ℝ _).sup (hg.eval_integrable X)
  apply (HasMean.mk hi rfl).mono ((HasMean.mk hj rfl).add (HasMean.const _ δ))
  intro w
  exact max_le (add_nonneg (le_max_left _ _) hd)
    ((hh _ _ (reading X.v X.matrix w)).trans (add_le_add_left (le_max_right _ _) _))

end Chaos

end Subthree.Frob.Residual.Retain
