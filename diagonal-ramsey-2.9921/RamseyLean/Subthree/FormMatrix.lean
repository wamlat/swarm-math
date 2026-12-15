import Subthree.StepMoments

/-! Fix the first slot of a trilinear form and identify the resulting rectangular matrix by its bilinear pairings. -/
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

def sectionMat (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (u : Vec I) : Matrix J K ℝ :=
  Quad.flatten ((form μ n x y z)ᵀ * u)

lemma section_pair (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (u : Vec I) (v : Vec J) (w : Vec K) :
    ⟪v,sectionMat μ n x y z u * w⟫ = ⟪u,act (form μ n x y z) v w⟫ := by
  rw [act]
  rw [show ⟪u,form μ n x y z * prodVec v w⟫ =
    ⟪(form μ n x y z)ᵀ*u,prodVec v w⟫ by rw [move_left,Matrix.transpose_transpose]]
  rw [prodVec,box_test,real_inner_comm]
  rfl

lemma vec_ext {u v : Vec I} (h : ∀ w, ⟪w,u⟫ = ⟪w,v⟫) : u = v := by
  have hh := h (u-v)
  rw [← sub_eq_zero,← inner_sub_right,real_inner_self_eq_norm_sq] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

lemma section_apply (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (u : Vec I) (w : Vec K) :
    sectionMat μ n x y z u * w = act (form μ n y x z) u w := by
  apply vec_ext
  intro v
  rw [section_pair,form_test,form_test]
  simp only [mul_left_comm (⟪u,x _⟫)]

end Localize

end Residual

end Subthree.Frob
