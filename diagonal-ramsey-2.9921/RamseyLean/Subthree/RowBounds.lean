import Subthree.Response

/-! The power estimate gives an exponential bound on retained rows.
An L¹ estimate on all rows also controls the negative direction of the
transpose, without any lower bound on the discarded denominators. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset Tails
open Overlaps.Cert (Arm)
variable {V : Type} [Fintype V] {p r u δ t : ℝ} {n : ℕ} {ρ : Weights V}
  {A : Arm V p r} {μ : Weights V} {x : V → ℝ}

lemma Cp (hu : 0 < u) (hd : 0 < δ) : 0 < C u δ := by
  unfold C relCost b; positivity
lemma Dp (hu : 0 < u) (hd : 0 < δ) : 0 < driftCost u δ := by
  unfold driftCost b; positivity

lemma log_test {x d : ℝ} (hd : d*x ≤ 1) (hx : 1 ≤ x) : d*(x-1) ≤ log x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  have hh : d ≤ x⁻¹ := by rwa [← one_div,le_div_iff₀ hp]
  have he : x⁻¹*(x-1) = 1 - x⁻¹ := by rw [mul_sub,inv_mul_cancel₀ hp.ne',mul_one]
  exact (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx)).trans_eq he

variable (h : Response A μ ρ n u δ x) (hB : 0 ≤ B u δ ρ A.ν)
include h hB

lemma point {i : V} (hi : 0 < μ.mass i) (ht : 0 ≤ t) (hl : t ≤ A.Δ i) :
    exp (t*F A n ρ i-B u δ ρ A.ν) ≤ 1+(x i)^n := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hh := h.error i hi
  have h0 : 0 ≤ x i ^ n := pow_nonneg (h.nonneg i hi) n
  by_cases hf : F A n ρ i ≤ 0
  · exact (exp_le_one_iff.mpr (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos ht hf).trans hB))).trans (le_add_of_nonneg_right h0)
  have h1 := mul_le_mul_of_nonneg_right hl (not_le.mp hf).le
  rcases le_total (x i) 1 with he|he
  · apply le_trans _ (le_add_of_nonneg_right h0)
    apply exp_le_one_iff.mpr
    linarith only [hh,h1,mul_nonpos_of_nonneg_of_nonpos (h.active i hi).le
      (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr he))]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  have hp : 0 < x i := zero_lt_one.trans_le he
  rw [← Real.log_le_log_iff (exp_pos _) (pow_pos hp _),log_exp,log_pow]
  linarith only [hh,h1,mul_le_mul_of_nonneg_left (log_test (h.upper i hi) he) hn]

lemma abs_point {i : V} (hi : 0 < μ.mass i) :
    |F A n ρ i| ≤ 2*((x i)^n + (B u δ ρ A.ν/A.β)*A.ratio i) - F A n ρ i := by
  have hd := h.active i hi
  have hp := A.bp
  rw [Arm.ratio,show B u δ ρ A.ν / A.β * (A.β / A.Δ i) = B u δ ρ A.ν/A.Δ i by field_simp]
  have hh := one_add_mul_le_pow (show -2 ≤ x i-1 by linarith [h.nonneg i hi]) n
  rw [add_sub_cancel] at hh
  have hv : F A n ρ i - (n:ℝ)*(x i-1) ≤ B u δ ρ A.ν / A.Δ i := by
    rw [le_div_iff₀ hd]
    linarith only [h.error i hi]
  rw [abs_le]
  constructor <;> linarith only [hv,hh,pow_nonneg (h.nonneg i hi) n,div_nonneg hB hd.le]

lemma l1 :
    μ.mean (fun i => |F A n ρ i|) ≤
    2*(1+B u δ ρ A.ν/A.β) + driftCost u δ * (1+KL ρ A.ν) := by
  apply (μ.mean_except (fun i hi => abs_point h hB hi)).trans
  rw [Weights.mean_sub,Weights.mean_scale,Weights.mean_add,Weights.mean_scale,h.shift,mul_one]
  linarith only [h.lower,h.moment]

end Subthree.Ent

