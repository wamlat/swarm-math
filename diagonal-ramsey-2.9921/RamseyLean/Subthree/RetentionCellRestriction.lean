import Subthree.RetentionCellSelector

/-! Relate localized matrices to their normalized row and column coordinates. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
namespace Split
variable [DecidableEq W] (D : Split μ A) {a c : A}

lemma select_proj (a : A) : IsProj (D.selector a) := by
  refine ⟨Matrix.diagonal_transpose _,?_⟩
  rw [selector,Matrix.diagonal_mul_diagonal]
  congr 1
  funext w
  unfold Sampling.hit
  split <;> simp

lemma select_orth (h : a ≠ c) : D.selector a * D.selector c = 0 := by
  rw [selector,selector,Matrix.diagonal_mul_diagonal]
  have he (w : W) : Sampling.hit (D.tag w = a) * Sampling.hit (D.tag w = c) = 0 := by
    by_cases ht : D.tag w = a
    · rw [Sampling.hit_zero (show D.tag w ≠ c by rwa [ht]),mul_zero]
    rw [Sampling.hit_zero ht,zero_mul]
  simp only [he,Matrix.diagonal_zero]

lemma select_encode (a : A) (ν : Weights V) (f : W → V → ℝ) :
    D.selector a * encode μ ν f = √(D.law.mass a) • encode (D.part a) ν f := by
  ext w v
  rw [select_row,Matrix.smul_apply,smul_eq_mul,encode,encode,Matrix.of_apply,Matrix.of_apply]
  simp only [← mul_assoc,D.root_identity]

lemma select_both (a : A) (f : W → W → ℝ) :
    D.selector a * encode μ μ f * D.selector a =
      D.law.mass a • encode (D.part a) (D.part a) f := by
  ext w v
  rw [select_encode,selector,Matrix.mul_diagonal]
  simp only [Matrix.smul_apply,smul_eq_mul,encode,Matrix.of_apply]
  calc
    _ = (√(D.law.mass a) * √((D.part a).mass w)) *
        (Sampling.hit (D.tag v = a) * √(μ.mass v)) * f w v := by ring
    _ = _ := by
      rw [D.root_identity,mul_mul_mul_comm (√(D.law.mass a)),Real.mul_self_sqrt (D.law.nonneg a)]
      ring


end Split

end Subthree.Frob.Residual.Retain
