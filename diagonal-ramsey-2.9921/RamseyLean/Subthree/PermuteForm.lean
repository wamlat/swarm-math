import Subthree.FormMatrix

/-! All three output splits have the same coefficients after permuting the labels. -/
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

omit [Fintype I] [Fintype J] [Fintype K] in
lemma form_entry (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (i : I) (j : J) (k : K) :
    form μ n x y z i (j,k) =
      n*μ.mean (fun l => x l i () * (y l j ()*z l k ())) := by
  simp only [form,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    analysis,rows,Matrix.of_apply,Weights.mean,productRows,prodVec,box,Tensor.vec,
    Equiv.refl_symm,Equiv.refl_apply]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _)]

omit [Fintype I] [Fintype J] [Fintype K] in
lemma form_flip (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (i : I) (j : J) (k : K) :
    form μ n x y z i (j,k) = form μ n x z y i (k,j) := by
  simp only [form_entry,mul_comm (y _ j ())]

omit [Fintype I] [Fintype J] [Fintype K] in
lemma form_rotate (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (i : I) (j : J) (k : K) :
    form μ n x y z i (j,k) = form μ n z x y k (i,j) := by
  rw [form_entry,form_entry]
  congr 2
  funext l
  ring

end Localize

end Residual

end Subthree.Frob
