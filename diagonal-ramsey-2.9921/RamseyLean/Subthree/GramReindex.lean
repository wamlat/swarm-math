import Subthree.SortedTruncation

/-! Reindexing a rectangular matrix preserves the Frobenius norm of either Gram matrix. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : Matrix (I × K) J ℝ} {G : Matrix U (L × V) ℝ} {D : Matrix L K ℝ}

omit [Fintype J] [Fintype L] in
lemma reindex_gram (Z : Matrix I J ℝ) (e : K ≃ I) (f : L ≃ J) :
    (Z.submatrix e f)ᵀ * Z.submatrix e f = (Zᵀ*Z).submatrix f f := by
  ext i j
  rw [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp]
  rfl

lemma reindex_fourth (Z : Matrix I J ℝ) (e : K ≃ I) (f : L ≃ J) :
    ‖(Z.submatrix e f)ᵀ * Z.submatrix e f‖ = ‖Zᵀ*Z‖ := by
  rw [reindex_gram]
  exact (same_size f f (A := Zᵀ*Z) (B := (Zᵀ*Z).submatrix f f) (fun _ _ => rfl)).symm

lemma same_fourth {A : Matrix I J ℝ} {B : Matrix K L ℝ}
    (e : K ≃ I) (f : L ≃ J) (h : ∀ i j, A (e i) (f j) = B i j) :
    ‖Aᵀ*A‖ = ‖Bᵀ*B‖ := by
  have hg : A.submatrix e f = B := Matrix.ext fun i j => h i j
  rw [← hg,reindex_fourth]

end Trim

end Residual

end Subthree.Frob
