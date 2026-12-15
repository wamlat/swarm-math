import Subthree.ScaledGram

/-! Large retained weights force a small operator bound for the rescaled sum of squares. -/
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

lemma inverse_bound (l : I × I) : (D.g n l)⁻¹ ≤ (t^2)⁻¹ := by
  rcases h.high l with hz|hp
  · rw [hz,_root_.inv_zero]
    positivity
  simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos h.level) hp

lemma scaled_order :
    ((t^2)⁻¹ • sumGram (D.cut n F) - sumGram (D.scaled n F)).PosSemidef := by
  rw [sumGram,smul_sum,sumGram,← sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  rw [scaled,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    inv_pow,Real.sq_sqrt (D.g_nonneg h.power.le _),← sub_smul]
  have hp : (D.cut n F i * (D.cut n F i)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (D.cut n F i)
  exact hp.smul (sub_nonneg.mpr (h.inverse_bound i))

lemma scaled_op : Op (sumGram (D.scaled n F)) t⁻¹ := by
  have ht := h.level
  apply op_le (sumGram_pos _) h.scaled_order (by positivity)
  intro L _ M
  have he := Op.smul h.bound (t^2)⁻¹ M
  rwa [abs_of_pos (by positivity : 0 < (t^2)⁻¹),
    show (t^2)⁻¹*t = t⁻¹ by field_simp] at he

end Cut


end Band

end Residual

end Subthree.Frob
