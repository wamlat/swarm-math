import Subthree.BandCut

/-! Divide the compressed matrices by the square root of their weights, retaining the zero eigenspaces. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

def scaled (n : ℝ) (F : Matrix I I ℝ) (l : I × I) :=
  (√(D.g n l))⁻¹ • D.cut n F l

lemma uncut_zero {l : I × I} (hz : D.g n l = 0) : D.uncut n l = 0 := by
  ext i j
  have he := congrArg (fun M : Matrix (I × I) (I × I) ℝ => M (i,j) l) (D.uncut_factor n)
  simpa only [table,Matrix.of_apply,Matrix.mul_diagonal,hz,mul_zero,Matrix.zero_apply] using he

lemma cut_zero {l : I × I} (hz : D.g n l = 0) (F : Matrix I I ℝ) : D.cut n F l = 0 := by
  rw [cut,compress,D.uncut_zero hz,Matrix.mul_zero,Matrix.zero_mul]

lemma rescale (hn : 0 ≤ n) (F : Matrix I I ℝ) (l : I × I) :
    √(D.g n l) • D.scaled n F l = D.cut n F l := by
  rcases (D.g_nonneg hn l).eq_or_lt with hz|hp
  · rw [scaled,D.cut_zero hz.symm,smul_zero,smul_zero]
  exact smul_inv_smul₀ (Real.sqrt_pos.mpr hp).ne' _

lemma scaled_table (n : ℝ) (F : Matrix I I ℝ) :
    table (D.scaled n F) =
      table (D.cut n F) * Matrix.diagonal (fun l => (√(D.g n l))⁻¹) := by
  ext ⟨i,j⟩ l
  rw [Matrix.mul_diagonal]
  exact mul_comm _ _

lemma scaled_symm (h : D.Cut n t F) (l : I × I) :
    (D.scaled n F l)ᵀ = D.scaled n F l := by
  rw [scaled,Matrix.transpose_smul,h.symm]


end Band

end Residual

end Subthree.Frob
