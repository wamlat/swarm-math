import Subthree.UnitFamily

/-! The new family has sum of squares dominated by the original compressed sum. -/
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

lemma cut_table (hn : 0 ≤ n) (F : Matrix I I ℝ) :
    table (D.cut n F) = table (D.scaled n F) * Matrix.diagonal (fun j => √(D.g n j)) := by
  ext ⟨i,k⟩ j
  rw [Matrix.mul_diagonal]
  change D.cut n F j i k = D.scaled n F j i k * √(D.g n j)
  rw [← D.rescale hn F j,Matrix.smul_apply,smul_eq_mul,mul_comm]

lemma table_weight (hn : 0 ≤ n) (F : Matrix I I ℝ) :
    table (D.scaled n F) * Matrix.diagonal (D.g n) * (table (D.scaled n F))ᵀ =
      table (D.cut n F) * (table (D.cut n F))ᵀ := by
  rw [D.cut_table hn F,Matrix.transpose_mul,Matrix.diagonal_transpose,
    ← Matrix.mul_assoc _ _ (table (D.scaled n F))ᵀ,Matrix.mul_assoc (table (D.scaled n F)) _ (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (D.g_nonneg hn _)]

lemma units_le (h : D.Cut n t F) :
    (sumGram (D.cut n F) - sumGram (units (D.scaled n F))).PosSemidef :=
  units_order _ _ h.scaled_gram (D.table_weight h.power.le F)

lemma unit_bound (h : D.Cut n t F) (hp : Prior μ x n d b a C) :
    ‖sumGram (units (D.scaled n F))‖ ≤ b*n * ‖encode μ μ D.N‖ :=
  (frob_le (sumGram_pos _) (D.units_le h)).trans (h.norm hp)


end Band

end Residual

end Subthree.Frob
