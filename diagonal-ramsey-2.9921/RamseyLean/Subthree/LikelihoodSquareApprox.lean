import Subthree.LikelihoodSineBudget

/-! An arbitrarily small square error bound suffices for testing against each fixed polynomial. -/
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

def SquareApprox (L : ℝ) (f : ScalarTest) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p e, Poly p ∧ Budget L ε e ∧ ∀ s τ u, parameters s τ ∈ boxSet L →
    (f s τ u - p s τ u)^2 ≤ e s τ u

lemma square_product_error {x y z E : ℝ} (hd : 0 < δ) (he : (y-z)^2 ≤ E) :
    |x*y - x*z| ≤ δ*x^2 + δ⁻¹*E := by
  rw [← mul_sub,← div_eq_inv_mul,← mul_le_mul_iff_right₀ hd,mul_add,
    mul_div_cancel₀ _ hd.ne']
  have h₁ := sq_nonneg (δ*|x| - |y-z|)
  rw [abs_mul]
  have hu : 0 ≤ δ*|x| * |y-z| := by positivity
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₁
  linarith only [he,hu,h₁]

lemma SquareApprox.weighted (hf : SquareApprox L f) (hL : 0 ≤ L) (hg : Poly g) :
    Approaches L (fun s τ u => g s τ u * f s τ u) := by
  intro ε he
  obtain ⟨M,hM,hb⟩ := hg.square_budget hL
  let δ := ε/2/(M+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,e,hp,hc,hf⟩ := hf _ (mul_pos hd (half_pos he))
  have hl : δ*M + δ⁻¹ * (δ*(ε/2)) ≤ ε := by
    rw [inv_mul_cancel_left₀ hd.ne']
    have heq : δ*(M+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  exact ⟨_,_,hg.mul hp,((hb.scale hd.le).add (hc.scale (inv_pos.mpr hd).le)).relax hl,
    fun s τ u hz => square_product_error hd (hf s τ u hz)⟩

end Chaos

end Subthree.Frob.Residual.Retain
