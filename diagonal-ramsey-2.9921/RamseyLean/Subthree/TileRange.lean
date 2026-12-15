import Subthree.TileRound

/-! Neither the stored error nor the stored magnitude can
overflow its 48-bit entry. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Round
open Tables Packed

variable {q m f : ℕ}

lemma slack_nn (q : ℕ) : 0 ≤ slack q := by
  have ha := val_pos q
  unfold slack
  positivity

lemma slack_le (hq : val q ≤ 1) : slack q ≤ 1 := by
  unfold slack
  simp only [Packed.den,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hq]

lemma upper_le (hq : val q ≤ 1) : val (upper q) ≤ 2 := by
  rw [upper,val,Nat.cast_add,add_div,← val]
  have hu : ((1000000000:ℕ):ℝ)/D ≤ 1 := by norm_num [D]
  exact (add_le_add hq hu).trans_eq (by norm_num)

lemma val_one : val D = 1 := by norm_num [val,D]

lemma small (hq : val q ≤ 1) (hm : val m ≤ 30) (hf : val f ≤ 2) :
    result q m f < Packed.limit := by
  have he : value q m f ≤ 121 := by
    apply (add_le_add (slack_le hq) (mul_le_mul (upper_le hq)
      (mul_le_mul hm hf (val_pos _) (by norm_num)) (mul_nonneg (val_pos m) (val_pos f))
      (by norm_num))).trans
    norm_num
  have hp := (bounds q m f).2.trans (add_le_add he le_rfl)
  have hl : (result q m f:ℝ) < Packed.limit := by
    rw [above,div_le_iff₀ Packed.den_pos] at hp
    apply hp.trans_lt
    norm_num [Packed.den,Packed.limit]
  exact_mod_cast hl

lemma mag_lb {F : ℂ} (h : ‖F‖ ≤ val (upper q)) (m : ℕ) :
    ‖F‖*val m + slack q ≤ above (result q m D) := by
  apply le_trans _ (bounds q m D).1
  rw [value,val_one,mul_one,add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (val_pos _))

lemma err_lb {F : ℂ} {X : Cell} {z : ℂ} (h : ‖F‖ ≤ val (upper q)) (m : ℕ)
    (hf : X.factor z ≤ val f) :
    slack q + ‖F‖*(val m*X.factor z) ≤ above (result q m f) := by
  apply le_trans _ (bounds q m f).1
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (val_pos _))
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right h (mul_nonneg (val_pos _) (val_pos _)))

end Round

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
