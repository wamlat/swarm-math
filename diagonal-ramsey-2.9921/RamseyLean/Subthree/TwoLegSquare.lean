import Subthree.OneLegNorm

/-! Write the squared norm after applying two maps as an inner product, one Gram matrix on each side. -/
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

open Quad (kron kron_transpose)

omit [Fintype I] [Fintype K] [Fintype H] [Fintype U] in
lemma kron_compose (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (C : Matrix J H ℝ) (D : Matrix L U ℝ) :
    kron A B * kron C D = kron (A*C) (B*D) :=
  (Matrix.mul_kronecker_mul _ _ _ _).symm

lemma two_leg_square [DecidableEq J] [DecidableEq K] (T : Matrix I (J × K) ℝ)
    (M : Matrix J L ℝ) (N : Matrix K U ℝ) :
    ‖T*kron M N‖^2 = ⟪T*kron (M*Mᵀ) (1 : Matrix K K ℝ),
      T*kron (1 : Matrix J J ℝ) (N*Nᵀ)⟫ := by
  rw [← real_inner_self_eq_norm_sq,move_right,move_right T,
    Matrix.mul_assoc,Matrix.mul_assoc,kron_transpose,kron_transpose,kron_compose,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one,kron_compose,
    Matrix.one_mul,Matrix.mul_one]

end Localize

end Residual

end Subthree.Frob
