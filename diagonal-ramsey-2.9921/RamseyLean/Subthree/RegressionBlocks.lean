import Subthree.FitRows

/-! Write the regression Gram matrix as a sum over the individual product observations. -/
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

def regressor (μ : Weights W) (n : ℝ) (w : W → Vec I) (y : W → Vec J) (z : W → Vec K) :=
  (form μ n w y z)ᵀ

omit [Fintype I] [Fintype J] [Fintype K] in
lemma regressor_eq (μ : Weights W) (n : ℝ) (w : W → Vec I)
    (y : W → Vec J) (z : W → Vec K) :
    regressor μ n w y z = n • ((analysis μ (productRows y z))ᵀ * analysis μ w) := by
  rw [regressor,form,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]

omit [Fintype I] in
lemma regressor_gram (μ : Weights W) (n : ℝ) (w : W → Vec I)
    (y : W → Vec J) (z : W → Vec K) :
    (regressor μ n w y z)ᵀ * regressor μ n w y z =
      fit n (analysis μ w) (analysis μ (productRows y z) * (analysis μ (productRows y z))ᵀ) := by
  simp only [regressor_eq,fit,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,Matrix.mul_assoc]

lemma fit_sum (μ : Weights W) (n : ℝ) (w : W → Vec I) (v : Fin m → W → Vec I)
    (e : Fin m → W → Vec J) :
    fit n (analysis μ w) (observation μ v e) =
      ∑ j, (regressor μ n w (v j) (e j))ᵀ * regressor μ n w (v j) (e j) := by
  simp only [observation_sum,regressor_gram,fit,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]

lemma fit_total (μ : Weights W) (n : ℝ) (w : W → Vec I) (v : Fin m → W → Vec I)
    (e : Fin m → W → Vec J) :
    (fit n (analysis μ w) (observation μ v e)).trace =
      ∑ j, ‖regressor μ n w (v j) (e j)‖^2 := by
  rw [fit_sum,Matrix.trace_sum]
  exact sum_congr rfl fun _ _ => gram_columns _


end Localize

end Residual

end Subthree.Frob
