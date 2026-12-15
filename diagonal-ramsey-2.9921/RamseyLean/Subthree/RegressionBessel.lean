import Subthree.RegressionBlocks

/-! The covariance of all regression coefficients is dominated by the covariance of the observed matrices. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

lemma Isotropic.rows (h : Isotropic Z n P) :
    IsProj (n • (Z*Zᵀ)) := by
  constructor
  · rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hg : (n • (Z*Zᵀ))*Z = Z := by
    rw [Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_smul,h.gram,h.range]
  rw [Matrix.mul_smul,← Matrix.mul_assoc,hg]

lemma bessel_gram (hi : Isotropic Z n P) (hn : 0 < n) (A : Matrix W J ℝ) :
    (n • (Aᵀ*A) - (n • (Aᵀ*Z)) * (n • (Aᵀ*Z))ᵀ).PosSemidef := by
  classical
  have he := (hi.rows.compl.pos.conjTranspose_mul_mul_same A).smul hn.le
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_transpose,smul_sub,Matrix.mul_assoc] using he

lemma regressor_order (hi : Isotropic (analysis μ w) n P) (hn : 0 < n)
    (y : W → Vec J) (z : W → Vec K) :
    (n • ((analysis μ (productRows y z))ᵀ * analysis μ (productRows y z)) -
      regressor μ n w y z * (regressor μ n w y z)ᵀ).PosSemidef := by
  rw [regressor_eq]
  exact bessel_gram hi hn _


end Localize

end Residual

end Subthree.Frob
