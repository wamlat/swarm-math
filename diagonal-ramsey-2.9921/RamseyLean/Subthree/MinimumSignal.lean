import Subthree.ShiftExchange
import Subthree.FourierExtreme

/-! The concrete frequency function for each smoothed objective. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns

open scoped ComplexConjugate

def density (p : Form) (δ : ℝ) (a b : Action) (u : ℝ) :=
  (((2*π)⁻¹ * weight u:ℝ):ℂ) * transform p δ a b u

variable {r q : Range} {a b : Action} {δ : ℝ} (p : Form)

lemma density_ne (δ : ℝ) (a b : Action) (u : ℝ) : density p δ a b u ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (by positivity) (weight_pos _)).ne')
    (Complex.exp_ne_zero _)

lemma weight_cap (u : ℝ) : weight u ≤ 4 := by
  apply mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 4)
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem signal (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a) (hb : Controlled q b)
    (hd : 0 < δ) : Signal p.s (density p δ a b) := by
  refine ⟨p.hs,(Complex.continuous_ofReal.comp (continuous_const.mul weight_cont)).mul
    (transform_cont p hr hq ha hb), (2*π)⁻¹*4*exp (ceiling p r q),δ,by positivity,hd,?_⟩
  intro u
  rw [density,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (mul_nonneg (by positivity) (weight_pos _).le)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (weight_cap u)
    (show 0 ≤ (2*π)⁻¹ by positivity)) (transform_bound p hr hq ha hb u)
    (norm_nonneg _) (by positivity))
  rw [sub_eq_add_neg,exp_add,neg_mul]
  simp [mul_assoc]

lemma H_conj (z : ℂ) (c : ℝ) : H (conj z) c = conj (H z c) := by
  rw [H,H,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by simp [core,den]

lemma K_conj {n : ℕ} (x : ArrayV n) (s u : ℝ) : K (act x) s (-u) = conj (K (act x) s u) := by
  rw [K_act,K_act,line_neg,map_sum]
  exact sum_congr rfl fun _ _ => by rw [H_conj,map_mul,Complex.conj_ofReal]

lemma phase_conj (δ u : ℝ) : phase p δ (-u) = conj (phase p δ u) := by
  simp [phase]

theorem density_conj {n m : ℕ} (x : ArrayV n) (y : ArrayV m) (δ u : ℝ) :
    density p δ (act x) (act y) (-u) = conj (density p δ (act x) (act y) u) := by
  have hw : weight (-u) = weight u := by rw [weight_eq,weight_eq,neg_sq]
  rw [density,density,hw,map_mul,Complex.conj_ofReal,transform,transform,← Complex.exp_conj,
    map_add,map_add,← K_conj,← K_conj,phase_conj]

end Kernel

end Subthree.Marginal.Extreme
