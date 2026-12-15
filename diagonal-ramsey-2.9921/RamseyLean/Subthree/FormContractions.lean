import Subthree.ThirdTensor

/-! Contractions in either input slot preserve any bound on the norm of the output split. -/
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

variable {z : W → Vec K} {F : Matrix K K ℝ}

omit [Fintype I] in
lemma form_right (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (Q : Matrix J J ℝ) (F : Matrix K K ℝ) :
    form μ n x (projectRows Q y) (projectRows F z) =
      form μ n x y z * (Quad.kron Q F)ᵀ := by
  rw [form,form,prod_map,Matrix.smul_mul,Matrix.mul_assoc]
  unfold projectRows
  rw [analysis_map]

lemma form_contraction (ha : Op (form μ n x y z) D) (hd : 0 ≤ D)
    (hq : Op Q 1) (hf : Op F 1) :
    Op (form μ n x (projectRows Q y) (projectRows F z)) D := by
  have hk : Op (Quad.kron Q F) 1 := by
    rw [← one_mul (1:ℝ)]
    exact Quad.kron_op hq hf zero_le_one zero_le_one
  rw [form_right]
  intro L _ X
  rw [Matrix.mul_assoc]
  apply (ha _).trans
  apply mul_le_mul_of_nonneg_left _ hd
  exact (Op.transpose hk zero_le_one X).trans_eq (one_mul _)

omit [Fintype W] in
lemma project_twice (P Q : Matrix I I ℝ) (x : W → Vec I) :
    projectRows P (projectRows Q x) = projectRows (P*Q) x :=
  funext fun _ => (Matrix.mul_assoc _ _ _).symm

omit [Fintype W] in
lemma project_nested {F : Matrix I I ℝ} (hp : IsProj P) (hf : IsProj F)
    (he : P*F = F) (x : W → Vec I) :
    projectRows F (projectRows P x) = projectRows F x := by
  rw [project_twice,reverse_support hp hf he]

end Localize

end Residual

end Subthree.Frob
