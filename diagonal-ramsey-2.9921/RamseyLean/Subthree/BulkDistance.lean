import Subthree.BulkSquares

/-! A weighted difference-of-squares estimate trades a small multiple of the energy for the squared projection error. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

lemma young {x y : ℝ} (ht : 0 < t) :
    |x-y| * (|x|+|y|) ≤ t*x^2 + (1+t⁻¹)*(x-y)^2 := by
  have hy : |y| ≤ |x| + |x-y| := by
    simpa only [sub_sub_cancel] using abs_sub x (x-y)
  have h : 2 * |x-y| * |x| ≤ t*x^2 + t⁻¹*(x-y)^2 := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
    nlinarith only [show 0 ≤ t^2*x^2 - 2*t * |x-y| * |x| + (x-y)^2 by
      have he := sq_nonneg (t*|x| - |x-y|)
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at he
      linarith only [he]]
  have he := mul_le_mul_of_nonneg_left hy (abs_nonneg (x-y))
  nlinarith only [he,h,sq_abs (x-y)]

lemma transfer {x y : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : |x^2 - smooth r x ^ 2| ≤ K*x^2 + a) :
    |x^2 - smooth r y ^ 2| ≤ (K+t)*x^2 + (1+t⁻¹)*(x-y)^2 + a := by
  apply (abs_sub_le _ (smooth r x ^ 2) _).trans
  apply (add_le_add h ((diff_square hr).trans (young ht))).trans_eq
  ring


end Bulk

end Subthree
