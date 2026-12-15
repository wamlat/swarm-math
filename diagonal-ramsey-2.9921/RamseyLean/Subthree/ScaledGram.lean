import Subthree.BandRescaling

/-! A diagonal bound on the Gram matrix of the rescaled family. -/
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

variable {D}
namespace Cut
variable (h : D.Cut n t F)
include h

lemma scaled_gram : (Matrix.diagonal (D.g n) -
    (table (D.scaled n F))ᵀ * table (D.scaled n F)).PosSemidef := by
  let r := fun l => (√(D.g n l))⁻¹
  have he := h.gram.conjTranspose_mul_mul_same (Matrix.diagonal r)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
    ← Orth.rotate_gram,Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal] at he
  have hu : (fun i => r i * D.g n i ^ 2 * r i) = D.g n := by
    funext i
    unfold r
    rw [mul_right_comm,← sq,inv_pow,Real.sq_sqrt (D.g_nonneg h.power.le i)]
    rcases (D.g_nonneg h.power.le i).eq_or_lt with hz|hp
    · simp [← hz]
    field_simp
  rw [hu] at he
  rw [D.scaled_table]
  exact he

lemma scaled_norm :
    ‖(table (D.scaled n F))ᵀ * table (D.scaled n F)‖^2 ≤ n^2*D.mass := by
  rw [← D.g_sum,← diag_norm]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply frob_le _ h.scaled_gram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (table (D.scaled n F))

end Cut


end Band

end Residual

end Subthree.Frob
