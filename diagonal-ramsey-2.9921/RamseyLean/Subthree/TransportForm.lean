import Subthree.PriorInterpolation

/-! An independent contraction of each factor preserves the rectangular operator bound. -/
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
lemma form_inputs (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (E : Matrix L J ℝ) (F : Matrix U K ℝ) :
    form μ n x (projectRows E y) (projectRows F z) =
      form μ n x y z * (Quad.kron E F)ᵀ := by
  rw [form,form,prod_map,Matrix.smul_mul,Matrix.mul_assoc]
  unfold projectRows
  rw [analysis_map]

lemma form_transport (ht : Op (form μ n x y z) b) (hb : 0 ≤ b)
    {G : Matrix H I ℝ} {E : Matrix L J ℝ} {F : Matrix U K ℝ}
    (hg : Op G 1) (he : Op E 1) (hf : Op F 1) :
    Op (form μ n (projectRows G x) (projectRows E y) (projectRows F z)) b := by
  rw [form_left,form_inputs]
  exact Op.weaken (Op.trans hg zero_le_one (Op.trans ht hb (Op.transpose
    (Quad.kron_op he hf zero_le_one zero_le_one) (by norm_num)))) (by simp)

end Localize

end Residual

end Subthree.Frob
