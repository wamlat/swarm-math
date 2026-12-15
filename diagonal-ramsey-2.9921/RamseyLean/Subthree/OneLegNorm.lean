import Subthree.QuarticProduct

/-! Moving an operator from one input to the corresponding output leaves the Frobenius norm unchanged. -/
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
  {U H : Type} [Fintype U] [Fintype H]

omit [Fintype I] [Fintype L] [Fintype U] in
lemma form_post (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (P : Matrix J L ℝ) (Q : Matrix K U ℝ) :
    form μ n x y z * Quad.kron P Q =
      form μ n x (projectRows Pᵀ y) (projectRows Qᵀ z) := by
  rw [form_inputs,Quad.kron_transpose,Matrix.transpose_transpose,Matrix.transpose_transpose]

lemma leg_left [DecidableEq K] (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (P : Matrix J L ℝ) :
    ‖form μ n x y z * Quad.kron P (1 : Matrix K K ℝ)‖ =
      ‖Pᵀ * form μ n y x z‖ := by
  rw [form_post,Matrix.transpose_one,Slots.project_id,← form_left,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),form_norm,form_norm]
  simp only [triple,mul_left_comm (kernel x _ _)]

lemma leg_right [DecidableEq J] (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (Q : Matrix K L ℝ) :
    ‖form μ n x y z * Quad.kron (1 : Matrix J J ℝ) Q‖ =
      ‖Qᵀ * form μ n z x y‖ := by
  rw [form_post,Matrix.transpose_one,Slots.project_id,← form_left,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),form_norm,form_norm]
  simp only [triple,mul_assoc,mul_comm]

end Localize

end Residual

end Subthree.Frob
