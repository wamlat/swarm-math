import Subthree.GridChecks

/-! Soundness of the exact comparisons, including the row-dependent
constant in the one-variable minimum. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Arithmetic
open Numeric Kernel

lemma pair_offset {w : PairRow} (h : w ∈ pairs) (hk : -62 ≤ w.k ∧ w.k ≤ 62)
    (y : ℝ) (hy : |y| ≤ theta) :
    (pairForm w h).offset + (pairForm w h).z * y ≤ capPair.v := by
  have hz : |w.z| ≤ 62/100 := by
    rw [PairRow.z,abs_div,abs_of_pos (by norm_num : (0:ℝ)<100)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact abs_le.mpr ⟨by exact_mod_cast hk.1,by exact_mod_cast hk.2⟩
  change 0 + w.z*y ≤ _
  rw [zero_add,capPair,ratio_val]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_mul hz hy (abs_nonneg _) (by norm_num)).trans (by norm_num [theta])

lemma solo_offset {w : SoloRow} (h : w ∈ solo) (hk : 0 ≤ w.k ∧ w.k ≤ 70)
    (y : ℝ) (hy : |y| ≤ theta) :
    (soloForm w h).offset + (soloForm w h).z * y ≤ capSolo.v := by
  have ha : 0 ≤ w.z := div_nonneg (by exact_mod_cast hk.1) (by norm_num)
  have hb : w.z ≤ 70/1000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk.2) (by norm_num)
  change w.z/2 + w.z*y ≤ _
  rw [capSolo,ratio_val]
  apply le_trans (add_le_add (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ)≤2))
    ((mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ha).trans
      (mul_le_mul_of_nonneg_right hb theta_pos.le)))
  norm_num [theta]

theorem pair_slack (w : PairRow) (h : w ∈ pairs) :
    w.bound < exp (pairForm w h).offset * (unit w.intermediate).v -
      surcharge (pairForm w h) 5 5 pairStep := by
  have hw := List.all_eq_true.mp check_pair w h
  rw [testPair,Bool.and_eq_true,decide_eq_true_eq,Q.lt_iff,Q.add] at hw
  have hc : surcharge (pairForm w h) 5 5 pairStep ≤ (pairCharge w).v := by
    have he := charge_bound 5 5 (p := pairForm w h) (ratio_val w.i 50)
      (ratio_val w.j 50) (pair_offset h hw.1) (by decide : 0 < pairDen) pair_denom
    simpa only [Nat.cast_ofNat,pairCharge] using he
  have hb : (target w.value).v = w.bound := by rw [target,ratio_val,PairRow.bound]; norm_num
  rw [hb] at hw
  rw [show (pairForm w h).offset = 0 from rfl,exp_zero,one_mul]
  linarith only [hw.2,hc]

theorem solo_slack (w : SoloRow) (h : w ∈ solo) :
    w.bound < exp (soloForm w h).offset * (unit w.intermediate).v -
      surcharge (soloForm w h) 1 0 soloStep := by
  have hw := List.all_eq_true.mp check_solo w h
  rw [testSolo,Bool.and_eq_true,decide_eq_true_eq,Q.lt_iff,Q.add,Q.mul] at hw
  have hc : surcharge (soloForm w h) 1 0 soloStep ≤ (soloCharge w).v := by
    have he := charge_bound 1 0 (p := soloForm w h) (ratio_val w.i 1000)
      Q.zero (solo_offset h hw.1) (by decide : 0 < soloDen) solo_denom
    simpa only [Nat.cast_one,Nat.cast_zero,soloCharge] using he
  have hb : (target w.value).v = w.bound := by rw [target,ratio_val,SoloRow.bound]; norm_num
  have ho : (ratio w.k.toNat 2000).v = (soloForm w h).offset := by
    rw [ratio_val,show (soloForm w h).offset = w.z/2 from rfl,SoloRow.z,
      ← Int.cast_natCast,Int.toNat_of_nonneg hw.1.1]
    norm_num
    ring
  have hl := (ratio w.k.toNat 2000).elo_ok
  rw [ho] at hl
  rw [hb] at hw
  linarith only [hw.2,hc,mul_le_mul_of_nonneg_right hl (unit w.intermediate).nn]


end Arithmetic

end Sampling

end Subthree.Marginal.Extreme
