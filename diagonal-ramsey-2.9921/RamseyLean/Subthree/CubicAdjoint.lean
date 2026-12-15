import Subthree.CycleMass

/-! The adjoint sends a tensor cube to the product of a matrix, its transpose and the matrix. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

open Quad (flatten vectorize)
variable {U : Matrix (I × J) K ℝ} {v : Vec J} {u : Vec I}

def cube (x : Vec K) := prodVec (prodVec x x) x

lemma pack_test (X : Matrix I J ℝ) (u : Vec I) (v : Vec J) :
    ⟪pack X,prodVec u v⟫ = ⟪X*v,u⟫ := prod_test (pack X) u v

lemma triple_test (X : Matrix I J ℝ) (u : Vec I) (v : Vec J) :
    ⟪X*(Xᵀ*u),X*v⟫ = ⟪(X*Xᵀ*X)*v,u⟫ := by
  rw [move_left,move_left,Matrix.transpose_transpose,Matrix.mul_assoc,
    Matrix.mul_assoc,real_inner_comm]

lemma cubic_adjoint (U : Matrix (I × J) K ℝ) (x : Vec K) :
    (cubic U)ᵀ*cube x =
      pack (flatten (U*x)*(flatten (U*x))ᵀ*flatten (U*x)) := by
  apply prod_ext
  intro u v
  rw [move_left,Matrix.transpose_transpose,cubic_apply,real_inner_comm,cube,pack_test,
    Matrix.mul_assoc,move_left,kron_transpose,kron_product,left_transpose,
    right_transpose,prod_test,triple_test,pack_test]

lemma cycle_test (U : Matrix (I × J) K ℝ) (x : Vec K) :
    ⟪cycle U*x,cube x⟫ = fourthSum (flatten (U*x)) := by
  rw [cycle,Matrix.mul_assoc,move_left,cubic_adjoint,
    ← flat_inner (Equiv.refl _)]
  change ⟪flatten (U*x),flatten (U*x)*(flatten (U*x))ᵀ*flatten (U*x)⟫ = _
  rw [Matrix.mul_assoc,fourthSum,← real_inner_self_eq_norm_sq,move_left,Matrix.transpose_transpose]


end Middle

end Localize

end Residual

end Subthree.Frob
