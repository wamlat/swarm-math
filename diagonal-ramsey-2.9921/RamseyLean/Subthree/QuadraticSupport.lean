import Subthree.QuadraticNorms

/-! The occupied pairs of slots give an exact support projection.
Its Frobenius norm is the number of occupied single slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

open Padded
variable [DecidableEq I]

def support (S : Finset I) : Matrix (I × I) (I × I) ℝ :=
  Matrix.diagonal fun j => if j ∈ S ×ˢ S then 1 else 0

lemma support_norm (S : Finset I) : ‖support S‖ = (S.card:ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [support,diag_norm]
  simp [ite_pow,pow_two,-Finset.mem_product]

omit [Fintype I] in
lemma row_zero (S : Finset I) (hs : ∀ w j, j ∉ S → x w j () = 0) (w : W)
    (j : I × I) (hj : j ∉ S ×ˢ S) : features μ x x w j = 0 := by
  rw [feature_entry]
  by_cases ha : j.1 ∈ S
  · have hb : j.2 ∉ S := fun h => hj (mem_product.mpr ⟨ha,h⟩)
    simp [hs w _ hb]
  simp [hs w _ ha]

lemma row_support (μ : Weights W) (S : Finset I) (hs : ∀ w j, j ∉ S → x w j () = 0) :
    features μ x x * support S = features μ x x := by
  ext w j
  rw [support, Matrix.mul_diagonal]
  split
  · exact mul_one _
  · rename_i hj
    rw [row_zero S hs w j hj,zero_mul]

lemma SG.supported (h : SG μ x n k C) :
    ∃ P : Matrix (I × I) (I × I) ℝ, Pᵀ = P ∧
      features μ x x * P = features μ x x ∧ ‖P‖ ≤ (k:ℝ)*n := by
  obtain ⟨S,hS,hs⟩ := h.support
  refine ⟨Quad.support S,Matrix.diagonal_transpose _,row_support μ S hs,?_⟩
  rw [support_norm]
  exact_mod_cast hS

end Quad
end Subthree.Frob
