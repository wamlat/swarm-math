import Subthree.ListSchedule

/-! The logarithms in the geometric test obey elementary bounds at the selected scale. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

variable {L₀ : ℝ}
namespace Schedule
variable (h : Schedule n N s L₀ m)
include h

lemma pos : 0 < s := lt_of_lt_of_le (by norm_num) h.large

lemma level_pos : 0 < L₀ := lt_of_lt_of_le (by norm_num) h.minimum

lemma size : 0 < N := lt_of_lt_of_le (zero_lt_one.trans_le h.count) h.length

lemma ratio_pos : 0 < ratio L₀ := inv_pos.mpr (pow_pos h.level_pos _)

lemma ratio_half : ratio L₀ ≤ 1/2 := by
  have ht : 1 ≤ L₀ := by linarith [h.minimum]
  unfold ratio
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (h.minimum.trans (le_self_pow₀ ht (by decide : 8 ≠ 0)))

lemma ratio_small : ratio L₀ < 1 := h.ratio_half.trans_lt (by norm_num)

lemma ratio_log : -log (ratio L₀) ≤ 16*((m:ℝ)+1)*s := by
  rw [ratio,h.level,scale,Real.log_inv,neg_neg,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  have hu := (Real.log_le_sub_one_of_pos h.pos).trans (sub_le_self _ zero_le_one)
  exact (le_of_eq (by ring : 8*(((m:ℝ)+1)*(2*log s)) = 16*(m+1)*log s)).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

lemma complement_log : -log (1-ratio L₀) ≤ 2*ratio L₀ := by
  have hh : 0 < 1-ratio L₀ := sub_pos.mpr h.ratio_small
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at he
  apply he.trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hh]
  nlinarith only [mul_nonneg h.ratio_pos.le (sub_nonneg.mpr h.ratio_half)]


end Schedule

end Coupling

end Subthree.Frob
