import Subthree.MaskedMatrix

/-! The exponential estimate controls the simultaneous size of
responses on any thin sublist, in either graph orientation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}

variable [DecidableEq I]

omit [Fintype V] [Fintype I] in
lemma select_response (μ : Weights W) (R : W → V → ℝ) (X : Matrix W I ℝ)
    (S : Finset I) (a : ℝ) (y : V) (l : I) :
    response μ R (selectCols X S a) y l =
      if l ∈ S then a⁻¹ * response μ R X y l else 0 := by
  by_cases hl : l ∈ S
  · simp only [response,selectCols,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,hl,ite_true,
      mul_assoc (a⁻¹),← mul_sum,mul_neg]
  simp [response,selectCols,hl]

omit [Fintype V] in
lemma select_length (μ : Weights W) (R : W → V → ℝ) (X : Matrix W I ℝ)
    (S : Finset I) (a : ℝ) (y : V) :
    lengthSq (imageRow μ (Weighted.flip R) (functions μ (selectCols X S a)) y) =
      (a^2)⁻¹ * ∑ l ∈ S, response μ R X y l ^ 2 := by
  simp only [lengthSq,response_image,neg_sq,select_response,ite_pow,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_pow,inv_pow,sum_ite_mem,univ_inter,mul_sum]

theorem select_exp (h : Bounds ν μ (Weighted.flip R) s b d) (hs : 0 < s)
    (ha : 0 < a) (hop : Op X (a / √s)) {S : Finset I} (ht : (S.card:ℝ) ≤ s) :
    ν.mean (fun y => exp ((exponent d / a^2) * ∑ l ∈ S, response μ R X y l ^ 2)) ≤ exp 1 := by
  have he := matrix_exponential h hs (select_op hop ha hs S) (select_norm hop ha hs ht)
    (by rw [inv_pow,Real.sq_sqrt hs.le,mul_inv_cancel₀ hs.ne'])
  simpa only [select_length,div_eq_mul_inv,mul_assoc] using he

end Subthree.Frob
