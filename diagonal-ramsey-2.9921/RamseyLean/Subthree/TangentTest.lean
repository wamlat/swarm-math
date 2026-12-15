import Subthree.FluxBounds

/-! Multiply the tangent inequality by its denominator. The
coefficient of the CDF changes sign at twice the shape, so choose
the corresponding end of the interval for the ratio. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def select (x m n : ℕ) := if x ≤ E*m then low x m n else high x m n

def tangent (p : Q) (m x n b : ℕ) : Bool :=
  let M := E*m
  let R := select x m n
  decide (0 < x) && decide (2*x ≤ E*(m+2*n)) && decide (E*M ≤ b*M + E*x) &&
    flux_le m x ((E*M + R*x - R*M)*p.d) ((b*M + E*x - E*M)*p.n)

lemma slope_select {x m n : ℕ} (hm : 0 < m) (hx : 0 < x) (he : 2*x ≤ E*(m+2*n)) :
    ((E:ℝ)*GammaLaw.ratio ((m:ℝ)/2) (val x/2)) * ((x:ℝ)-(E:ℝ)*m) ≤
      (select x m n:ℝ) * ((x:ℝ)-(E:ℝ)*m) := by
  have hh := sweep_sound hm hx he
  unfold select
  split
  · rename_i hu
    have hs : (x:ℝ) ≤ (E:ℝ)*m := by exact_mod_cast hu
    apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr hs)
    rw [mul_comm]
    exact (div_le_iff₀ base).mp hh.1
  rename_i hu
  have hs : (E:ℝ)*m ≤ (x:ℝ) := by exact_mod_cast (le_of_not_ge hu)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs)
  rw [mul_comm]
  exact (le_div_iff₀ base).mp hh.2

lemma rational_shift {z : ℝ} {p : Q} {l u r s : ℕ} (hz : 0 ≤ z)
    (hs : s ≤ r) (he : z * (↑((l-u)*p.d:ℕ):ℝ) ≤ (↑((r-s)*p.n:ℕ):ℝ)) :
    z * ((l:ℝ)-u) ≤ p.v * ((r:ℝ)-s) := by
  have h : (l:ℝ) - u ≤ ((l-u:ℕ):ℝ) := by
    rcases le_total l u with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      exact sub_nonpos.mpr (by exact_mod_cast h)
    rw [Nat.cast_sub h]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hs] at he
  apply (mul_le_mul_of_nonneg_left h hz).trans
  rw [Q.v,div_mul_eq_mul_div,le_div_iff₀ p.dp,mul_assoc,mul_comm (p.n:ℝ)]
  exact he

theorem tangent_bound {p : Q} {m x n b : ℕ} (hm : 0 < m)
    (h : tangent p m x n b = true) :
    Qm m x * ((E:ℝ)*m) + (GammaLaw.cdf ((m:ℝ)/2) (val x/2) - p.v) *
      ((x:ℝ)-(E:ℝ)*m) ≤ p.v * val b * ((E:ℝ)*m) := by
  simp only [tangent,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,he⟩,hs⟩,hf⟩ := h
  have hp := Qm_pos hm hx
  have hl := rational_shift (p := p) hp.le hs (above_flux hm hx hf)
  push_cast at hl
  have hu := mul_le_mul_of_nonneg_left (slope_select hm hx he) hp.le
  have hq : Qm m x * GammaLaw.ratio ((m:ℝ)/2) (val x/2) =
      GammaLaw.cdf ((m:ℝ)/2) (val x/2) :=
    mul_div_cancel₀ _ hp.ne'
  apply (mul_le_mul_iff_right₀ base).mp
  have hb : (E:ℝ)*val b = b := mul_div_cancel₀ _ base.ne'
  linear_combination hl + hu + (E:ℝ)*((E:ℝ)*m-x)*hq - p.v*((E:ℝ)*m)*hb

end Enclose
end Subthree.Regular
