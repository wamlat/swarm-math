import Subthree.GramTests

/-! The energy is linear in the two Gram matrices separately. -/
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

def onLeft (A : Matrix (I × J) K ℝ) (Q : Matrix J J ℝ) : Matrix I I ℝ →ₗ[ℝ] ℝ where
  toFun P := ⟪A,kron P Q*A⟫
  map_add' := by
    intro P P'
    rw [show kron (P+P') Q = kron P Q+kron P' Q from Matrix.add_kronecker P P' Q,Matrix.add_mul,inner_add_right]
  map_smul' := by
    intro a P
    rw [show kron (a • P) Q = a • kron P Q from Matrix.smul_kronecker a P Q,Matrix.smul_mul,real_inner_smul_right]
    rfl

def onRight (A : Matrix (I × J) K ℝ) (P : Matrix I I ℝ) : Matrix J J ℝ →ₗ[ℝ] ℝ where
  toFun Q := ⟪A,kron P Q*A⟫
  map_add' := by
    intro Q Q'
    rw [show kron P (Q+Q') = kron P Q+kron P Q' from Matrix.kronecker_add P Q Q',Matrix.add_mul,inner_add_right]
  map_smul' := by
    intro a Q
    rw [show kron P (a • Q) = a • kron P Q from Matrix.kronecker_smul a P Q,Matrix.smul_mul,real_inner_smul_right]
    rfl

lemma kron_energy (A : Matrix (I × J) K ℝ) (S : Matrix L I ℝ) (T₀ : Matrix V J ℝ) :
    onRight A (Sᵀ*S) (T₀ᵀ*T₀) = ‖kron S T₀*A‖^2 := by
  change ⟪A,kron (Sᵀ*S) (T₀ᵀ*T₀)*A⟫ = _
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,kron_transpose]
  erw [← Matrix.mul_kronecker_mul]
  rfl

lemma projection_energy (A : Matrix (I × J) K ℝ) (hp : IsProj P) (hq : IsProj Q) :
    onLeft A Q P = ‖kron P Q*A‖^2 := (block_energy (pair_proj hp hq) A).symm


end Middle

end Localize

end Residual

end Subthree.Frob
