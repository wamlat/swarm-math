import Subthree.LikelihoodUniformApprox

/-! Apply one-dimensional Weierstrass approximation on the bounded range of a multiplier. -/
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

lemma Multiplier.continuous (hL : 0 ≤ L) (hf : Multiplier L f) {φ : ℝ → ℝ} (hc : Continuous φ) :
    Multiplier L (fun s τ u => φ (f s τ u)) := by
  obtain ⟨b,hb,hx⟩ := hf.1
  have hi (s τ u) (hz : parameters s τ ∈ boxSet L) :
      f s τ u ∈ Set.Icc (-b) b := abs_le.mp (hx s τ u hz)
  constructor
  · obtain ⟨C,hC⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 0,le_max_right _ _,?_⟩
    intro s τ u hz
    rw [← Real.norm_eq_abs]
    exact (hC _ (hi s τ u hz)).trans (le_max_left _ _)
  intro w hw
  apply Approaches.uniform hL _ hw
  intro δ hd
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-b) b φ hc.continuousOn δ hd
  exact ⟨_,hf.polynomial p,fun s τ u hz =>
    (abs_sub_comm _ _).trans_le (hp _ (hi s τ u hz)).le⟩

end Chaos

end Subthree.Frob.Residual.Retain
