import Subthree.RectangularSums

/-! Left and right square sums for the family act on matrices of arbitrary width. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

lemma total_left (h : Op (sumGram (fun k => (A k)ᵀ)) b) (X : Matrix I L ℝ) :
    ∑ k, ‖A k*X‖^2 ≤ b*‖X‖^2 := by
  have hh : ∑ k, ‖A k*X‖^2 = ⟪X,sumGram (fun k => (A k)ᵀ)*X⟫ := by
    rw [sumGram,Matrix.sum_mul,inner_sum]
    apply sum_congr rfl
    intro k _
    rw [← real_inner_self_eq_norm_sq,move_left,Matrix.mul_assoc,Matrix.transpose_transpose]
  rw [hh,real_inner_comm,sq,← mul_assoc]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

lemma total_right_rect (h : Op (sumGram A) b) (Y : Matrix L J ℝ) :
    ∑ k, ‖Y*A k‖^2 ≤ b*‖Y‖^2 := by
  have he : Op (sumGram (fun k => ((A k)ᵀ)ᵀ)) b := by
    simp only [Matrix.transpose_transpose]
    exact h
  have hh := total_left (A := fun k => (A k)ᵀ) he Yᵀ
  rw [Matrix.frobenius_norm_transpose] at hh
  conv_lhs =>
    arg 2
    ext k
    rw [← Matrix.frobenius_norm_transpose,Matrix.transpose_mul]
  exact hh

lemma family_pair_rect (hl : Op (sumGram A) b) (hr : Op (sumGram (fun k => (A k)ᵀ)) b)
    (hb : 0 ≤ b) (X : Matrix I I ℝ) (Y : Matrix J J ℝ) :
    ⟪∑ k, A k * X * (A k)ᵀ,Y⟫ ≤ b*‖X‖*‖Y‖ := by
  rw [sum_inner]
  conv_lhs =>
    arg 2
    ext k
    rw [move_right,Matrix.transpose_transpose]
  apply (sum_le_sum fun k _ => inner_le (A k*X) (Y*A k)).trans
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖A k*X‖) (fun k => ‖Y*A k‖)).trans
  apply (mul_le_mul (total_left hr X) (total_right_rect hl Y)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  ring

end Localize

end Residual

end Subthree.Frob
