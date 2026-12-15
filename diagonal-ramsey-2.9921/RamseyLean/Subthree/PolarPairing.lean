import Subthree.PolarFactor

/-! Transfer a Gram matrix to the other orientation by a contraction.
For an arbitrary rectangular test, apply Cauchy–Schwarz to the common
positive factors from its polar decomposition. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem polar_gram (A : Matrix I J ℝ) :
    ∃ P : Matrix I J ℝ, Op P 1 ∧ A*Aᵀ = P*(Aᵀ*A)*Pᵀ := by
  obtain ⟨P,H,hp,he,hh⟩ := polar A
  have ht : (Pᵀ*A)ᵀ = Pᵀ*A := by rw [hh,Matrix.transpose_mul,Matrix.transpose_transpose]
  have h₁ : (Pᵀ*A)ᵀ*(Pᵀ*A) = Aᵀ*A := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,he]
  have h₂ : (Pᵀ*A)*(Pᵀ*A)ᵀ = Aᵀ*A := by rw [ht] at h₁ ⊢; exact h₁
  refine ⟨P,hp,?_⟩
  calc
    _ = (P*(Pᵀ*A))*(P*(Pᵀ*A))ᵀ := by rw [he]
    _ = _ := by
      rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc P,h₂]

lemma inner_product_bound (A : Matrix I J ℝ) (B : Matrix K J ℝ)
    (X : Matrix I L ℝ) (Y : Matrix K L ℝ) :
    ⟪A*Bᵀ,X*Yᵀ⟫^2 ≤ ⟪A*Aᵀ,X*Xᵀ⟫ * ⟪B*Bᵀ,Y*Yᵀ⟫ := by
  rw [swap_pair,swap_pair,swap_pair,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    ← mul_pow]
  have h := norm_inner_le_norm (𝕜 := ℝ) (Aᵀ*X) (Bᵀ*Y)
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem polar_pairing (A : Matrix I J ℝ) (B : Matrix K J ℝ) (Z : Matrix I K ℝ) :
    ∃ P : Matrix I K ℝ, Op P 1 ∧
      ⟪A*Bᵀ,Z⟫^2 ≤ ⟪A*Aᵀ,Z*Pᵀ⟫ * ⟪B*Bᵀ,Pᵀ*Z⟫ := by
  obtain ⟨P,H,hp,he,hh⟩ := polar Z
  refine ⟨P,hp,?_⟩
  have hs : P*H*Hᵀ = Z := by rw [Matrix.mul_assoc,← hh,he]
  have h := inner_product_bound A B (P*H) H
  rw [Matrix.transpose_mul P H,← Matrix.mul_assoc (P*H),hs,← hh] at h
  exact h

end Subthree.Frob
