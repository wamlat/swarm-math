import Subthree.PriceTail
import Subthree.NormalSquare

/-! Compare the absolute normal quantile to a pair of grid points. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

open Set
noncomputable def grid (u : ℕ) := (u:ℝ)/A

lemma apos : 0 < (A:ℝ) := by norm_num [A]
lemma A_sq : (A:ℝ)^2 = E := by norm_num [E,A]
lemma grid_nn (u) : 0 ≤ grid u := div_nonneg (Nat.cast_nonneg _) apos.le
lemma grid_sq (u) : (grid u)^2 = val (u^2) := by
  rw [grid,div_pow,A_sq,val,Nat.cast_pow]

lemma distance_value (p : Q) : (distance p:ℝ)/p.d = |2*p.v-1| := by
  have hd := p.dp
  have hh : 2*p.v-1 = (2*(p.n:ℝ)-p.d)/p.d := by
    rw [Q.v]; field_simp
  rw [hh,abs_div,abs_of_pos hd,distance]
  rcases le_total p.d (2*p.n) with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]

lemma gamma_grid (u : ℕ) :
    GammaLaw.cdf ((↑(1:ℕ):ℝ)/2) (val (u^2)/2) = 2*Normal.C (grid u)-1 := by
  rw [Nat.cast_one,← grid_sq,Normal.square (grid_nn _)]

lemma gamma_abs {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    2*Normal.C |Normal.z p|-1 = |2*p-1| := by
  have hz : Normal.C 0 = 1/2 := by
    have h := Normal.reflect_cdf 0
    rw [neg_zero] at h
    linarith only [h]
  rcases le_total 0 (Normal.z p) with h|h
  · have he := Normal.strict.monotone h
    rw [hz,Normal.inv hp] at he
    rw [abs_of_nonneg h,Normal.inv hp,abs_of_nonneg (by linarith : 0 ≤ 2*p-1)]
  have he := Normal.strict.monotone h
  rw [hz,Normal.inv hp] at he
  rw [abs_of_nonpos h,Normal.reflect_cdf,Normal.inv hp,abs_of_nonpos (by linarith : 2*p-1 ≤ 0)]
  ring

lemma lower_real {p : Q} {l : ℕ} (hp : p.v ∈ Ioo (0:ℝ) 1) (hl : lowerEnd p l = true) :
    grid l ≤ |Normal.z p.v| := by
  simp only [lowerEnd,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hl
  rcases hl with rfl|⟨hc,hf⟩
  · simp [grid]
  by_cases hz : l = 0
  · simp [grid,hz]
  have hx := pow_pos (Nat.pos_of_ne_zero hz) 2
  have he := above_flux (m := 1) (by decide) hx hf
  have hb := (sweep_sound (m := 1) (n := 36) (by decide) hx hc).2
  have hq := Qm_pos (m := 1) (by decide) hx
  have hu := mul_le_mul_of_nonneg_left hb hq.le
  unfold Qm at hq
  rw [Qm,GammaLaw.ratio,mul_div_cancel₀ _ hq.ne',gamma_grid] at hu
  have hu' : Qm 1 (l^2) * val (high (l^2) 1 36) ≤ (distance p:ℝ)/p.d := by
    rw [val,← mul_div_assoc,div_le_div_iff₀ base p.dp,mul_assoc,mul_comm _ (E:ℝ)]
    push_cast at he
    exact he
  have ha := hu.trans hu'
  rw [distance_value,← gamma_abs hp] at ha
  exact Normal.strict.le_iff_le.mp (by linarith only [ha])

lemma upper_real {p : Q} {u : ℕ} (hp : p.v ∈ Ioo (0:ℝ) 1) (hu : upperEnd p u = true) :
    |Normal.z p.v| ≤ grid u := by
  simp only [upperEnd,Bool.and_eq_true,decide_eq_true_eq] at hu
  obtain ⟨⟨hz,hc⟩,hf⟩ := hu
  have hx := pow_pos hz 2
  have he := below_flux (m := 1) (by decide) hx hf
  have hb := (sweep_sound (m := 1) (n := 36) (by decide) hx hc).1
  have hq := Qm_pos (m := 1) (by decide) hx
  have hl := mul_le_mul_of_nonneg_left hb hq.le
  unfold Qm at hq
  rw [Qm,GammaLaw.ratio,mul_div_cancel₀ _ hq.ne',gamma_grid] at hl
  have hl' : (distance p:ℝ)/p.d ≤ Qm 1 (u^2) * val (low (u^2) 1 36) := by
    rw [val,← mul_div_assoc,div_le_div_iff₀ p.dp base,mul_assoc,mul_comm _ (E:ℝ)]
    push_cast at he
    exact he
  have ha := hl'.trans hl
  rw [distance_value,← gamma_abs hp] at ha
  exact Normal.strict.le_iff_le.mp (by linarith only [ha])

end Enclose
end Subthree.Regular
