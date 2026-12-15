import Subthree.LikelihoodMultiplierProduct

/-! Finite sums, products and evaluation of arbitrary univariate polynomials preserve the approximation property. -/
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

lemma Multiplier.pow (hf : Multiplier L f) (n : ℕ) :
    Multiplier L (fun s τ u => (f s τ u)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Multiplier.fixed 1 L
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma Multiplier.total {F : A → ScalarTest} (h : ∀ i, Multiplier L (F i)) :
    Multiplier L (fun s τ u => ∑ i, F i s τ u) := by
  suffices ∀ S : Finset A, Multiplier L (fun s τ u => ∑ i ∈ S, F i s τ u) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Multiplier.fixed 0 L
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

lemma Multiplier.polynomial (hf : Multiplier L f) (p : Polynomial ℝ) :
    Multiplier L (fun s τ u => p.eval (f s τ u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (Multiplier.fixed a L).mul (hf.pow n)

end Chaos

end Subthree.Frob.Residual.Retain
