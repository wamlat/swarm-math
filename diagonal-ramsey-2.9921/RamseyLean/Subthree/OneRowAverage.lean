import Subthree.IndependentCosts

/-! Use one averaged inequality to select a row with simultaneous bounds. -/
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

def rowRate (ξ C B : ℝ) := ξ/2/(1+|C|+|B|)

lemma rowRate_pos (hξ : 0 < ξ) (C B : ℝ) : 0 < rowRate ξ C B := by
  unfold rowRate
  positivity

lemma rowRate_le (hξ : 0 < ξ) (C B : ℝ) : rowRate ξ C B * (C+B) ≤ ξ/2 := by
  have he : C+B ≤ 1+|C|+|B| := by linarith only [le_abs_self C,le_abs_self B]
  exact (mul_le_mul_of_nonneg_left he (rowRate_pos hξ _ _).le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

variable {g t f : W → ℝ}

lemma row_average (hn : 0 < n) (hξ : 0 < ξ) (hg : n*ξ < μ.mean g)
    (ht : μ.mean (fun i => t i^2) ≤ C*n^2) (hf : μ.mean f ≤ B) :
    ∃ i, n^2*(ξ/2)+rowRate ξ C B*(t i^2+n^2*f i) < n*g i := by
  by_contra! hi
  have hu := μ.mean_mono hi
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const,Weights.mean_scale,
    Weights.mean_add,Weights.mean_scale] at hu
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add ht (mul_le_mul_of_nonneg_left hf (sq_nonneg n))) (rowRate_pos hξ C B).le
  linarith only [hu,hv,mul_le_mul_of_nonneg_left (rowRate_le hξ C B) (sq_nonneg n),
    mul_lt_mul_of_pos_left hg hn]


end Localize

end Residual

end Subthree.Frob
