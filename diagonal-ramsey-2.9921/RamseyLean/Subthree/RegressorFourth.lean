import Subthree.RegressionBessel

/-! Bound the fourth power sum of one regressor by a mixed fourth Gram moment. -/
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

def fourthSum (A : Matrix J I ℝ) := ‖Aᵀ*A‖^2

lemma regressor_fourth (hi : Isotropic (analysis μ w) n P) (hn : 0 < n)
    (y : W → Vec J) (z : W → Vec K) :
    fourthSum (regressor μ n w y z) ≤
      n^2 * μ.avg (fun i k => kernel y i k ^ 2 * kernel z i k ^ 2) := by
  let A := regressor μ n w y z
  have hp : (A*Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  rw [fourthSum,← gram_norm]
  apply (pow_le_pow_left₀ (norm_nonneg _) (frob_le hp (regressor_order hi hn y z)) 2).trans_eq
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← gram_norm,analysis_left,
    ← real_inner_self_eq_norm_sq,encode_inner,← Weights.avg_rows]
  simp only [product_kernel,← sq,mul_pow]


end Localize

end Residual

end Subthree.Frob
