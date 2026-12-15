import Subthree.LikelihoodMultiplierSum

/-! Approximate the first bounded factor with its polynomial weight, then use the resulting polynomial as the weight for the second. -/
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

lemma product_error {u v w p q d e : ℝ} (hv : |v| ≤ b) (hp : |w*u - p| ≤ d)
    (hq : |p*v - q| ≤ e) : |w*(u*v) - q| ≤ b*d + e := by
  rw [show w*(u*v)-q = v*(w*u-p) + (p*v-q) by ring]
  apply (abs_add_le _ _).trans (add_le_add _ hq)
  rw [abs_mul]
  exact mul_le_mul hv hp (abs_nonneg _) ((abs_nonneg _).trans hv)

lemma Multiplier.mul (hf : Multiplier L f) (hg : Multiplier L g) :
    Multiplier L (fun s τ u => f s τ u * g s τ u) := by
  obtain ⟨a,ha,h₁⟩ := hf.1
  obtain ⟨b,hb,h₂⟩ := hg.1
  refine ⟨⟨a*b,mul_nonneg ha hb,?_⟩,?_⟩
  · intro s τ u h
    rw [abs_mul]
    exact mul_le_mul (h₁ s τ u h) (h₂ s τ u h) (abs_nonneg _) ha
  intro w hw ε he
  have hδ := div_pos (half_pos he) (by positivity : 0 < b+1)
  obtain ⟨p,d,hp,hd,hu⟩ := hf.2 w hw _ hδ
  obtain ⟨q,e,hq,hv,hy⟩ := hg.2 p hp _ (half_pos he)
  have hx : b*(ε/2/(b+1))+ε/2 ≤ ε := by
    have hl : (b+1)*(ε/2/(b+1)) = ε/2 := mul_div_cancel₀ _ (by positivity)
    linarith
  exact ⟨q,_,hq,((hd.scale hb).add hv).relax hx,fun s τ u h =>
    product_error (h₂ s τ u h) (hu s τ u h) (hy s τ u h)⟩

end Chaos

end Subthree.Frob.Residual.Retain
