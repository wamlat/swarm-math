import Subthree.LikelihoodFactorialRatio

/-! Sufficiently small frequencies have polynomial error envelopes with geometrically decreasing Gaussian expectation. -/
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

lemma sine_budget (hL : 0 ≤ L) (hr : 0 ≤ r) (d : ℕ) (he : 4*r ≤ rate (readSize L d)) (k : ℕ) :
    Budget L ((1/4:ℝ)^k * (2*envelope (readSize L d)))
      (fun _ _ u => sineRemainder r k (u d)) := by
  refine ⟨Poly.sineRemainder _ _ _,?_⟩
  intro I J _ _ _ b T hb ht hs
  have h := (reading_power hL hb ht hs d (2*k)).scale (sq_nonneg (r^k/(k.factorial:ℝ)))
  rw [momentLimit,← mul_assoc] at h
  have hx := ratio_estimate hr (rate_pos (size_nn hL d)) he k
  have hy := h.weaken (mul_le_mul_of_nonneg_right hx
    (by unfold envelope; positivity : 0 ≤ 2*envelope (readSize L d)))
  simpa only [(even_two_mul k).pow_abs] using! hy

end Chaos

end Subthree.Frob.Residual.Retain
