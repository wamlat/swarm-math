import Subthree.ProductRows

/-! Flatten the scaled mixed moment with a specified output slot. Its squared norm is the triple Gram average. -/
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

variable {z : W → Vec K}

def form (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :=
  n • ((analysis μ x)ᵀ * analysis μ (productRows y z))

lemma form_norm (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    ‖form μ n x y z‖^2 = n^2 * triple μ x y z := by
  have he := cross (analysis μ x)ᵀ (analysis μ (productRows y z))ᵀ
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose,analysis_left,
    analysis_left,encode_inner,← Weights.avg_rows] at he
  rw [form,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,he]
  simp only [triple,product_kernel]

lemma form_first (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) :
    ‖form μ n x x y‖^2 = n^2 * mixedThird μ x y := by
  rw [form_norm]
  simp only [triple,mixedThird,sq,mul_assoc]

lemma form_last (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) :
    ‖form μ n y x x‖^2 = n^2 * mixedThird μ x y := by
  rw [form_norm]
  simp only [triple,mixedThird,sq,mul_comm (kernel y _ _)]

omit [Fintype J] [Fintype K] [Fintype L] in
lemma form_left (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (A : Matrix L I ℝ) :
    form μ n (projectRows A x) y z = A * form μ n x y z := by
  rw [form,form,Matrix.mul_smul]
  unfold projectRows
  rw [analysis_map,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

end Localize

end Residual

end Subthree.Frob
