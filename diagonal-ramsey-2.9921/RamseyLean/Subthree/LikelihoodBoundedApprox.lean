import Subthree.LikelihoodBoxCost

/-! Every bounded continuous function of a measurement polynomial has a polynomial approximation with a polynomial bound on the pointwise error. -/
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

lemma Multiplier.approaches (hf : Multiplier L f) : Approaches L f := by
  simpa only [one_mul] using hf.2 _ (Poly.fixed 1)

theorem Poly.bounded_approx (hf : Poly f) (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφ : BoundedTest φ) :
    Approaches L (fun s τ u => φ (f s τ u)) := by
  intro ε he
  obtain ⟨D,hD⟩ := box_error hL hf hφ
  obtain ⟨C,hC,hd⟩ := reading_energy_budget hL D
  let δ := ε/2/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM,hm⟩ := hD δ hδ
  have hc := ((hf.folded hL hM).continuous hL hφ.1).approaches
  obtain ⟨p,e,hp,hb,hx⟩ := hc _ (half_pos he)
  have hl : δ*C + ε/2 ≤ ε := by
    have h₁ : δ*(C+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨p,_,hp,((hd.scale hδ.le).add hb).relax hl,?_⟩
  intro s τ u hz
  exact (abs_sub_le _ _ _).trans (add_le_add (hm s τ u) (hx s τ u hz))

end Chaos

end Subthree.Frob.Residual.Retain
