import Subthree.FullBranch

/-! A single fixed branch leaves an ordinary product of two matrices. -/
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

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable {P Q R₀ S₀ : Type} [Fintype P] [Fintype Q] [Fintype R₀] [Fintype S₀]

omit [Fintype I] [Fintype P] [Fintype Q] in
lemma fix_right (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (M : Matrix J P ℝ) (v : Vec K) (i : I) (p : P) (q : Q) :
    (form μ n x y z * kron M (repeatCol Q v)) i (p,q) =
      (sectionMat μ n z x y v * M) i p := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  change _ = ((form μ n z x y)ᵀ * v) (i,j) () * M j p
  rw [Matrix.mul_apply,sum_mul]
  apply sum_congr rfl
  intro k _
  change form μ n x y z i (j,k) * (M j p * v k ()) = form μ n z x y k (i,j) * v k () * M j p
  rw [form_rotate]
  ring

lemma norm_fixed (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (M : Matrix J P ℝ) (v : Vec K) (h : Fintype.card Q = 1) :
    ‖form μ n x y z * kron M (repeatCol Q v)‖ =
      ‖sectionMat μ n z x y v * M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square]
  simp only [Fintype.sum_prod_type,fix_right,sum_const,card_univ,h,one_smul]

end Fork

end Localize

end Residual

end Subthree.Frob
