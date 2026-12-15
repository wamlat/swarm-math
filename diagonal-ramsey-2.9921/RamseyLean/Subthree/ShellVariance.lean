import Subthree.ShellPath

/-! Sum the coordinate gains. The linear part gives twice the
mean square displacement and the quadratic cost removes half. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable {C : Ellipsoid m}
namespace Shell
variable (S : Shell C)

open Box
variable {d : ℝ}

variable (v : Fin m → ℝ) {c e : ℝ}

def gain := ∫ Y, (S.shift v Y)^2 ∂S.level.law

lemma gain_int : Integrable (fun Y => (S.shift v Y)^2) S.level.law :=
  S.level.continuous_int ((S.shift_cont v).pow 2)

lemma combine (a : Fin m → ℝ) {f : (Fin m → ℝ) → ℝ}
    (hf : ∀ i, Integrable (fun Y => Y i * f Y) S.level.law) :
    (∑ i, a i * ∫ Y, Y i * f Y ∂S.level.law) =
    ∫ Y, quadratic a Y * f Y ∂S.level.law := by
  have he (Y) : quadratic a Y * f Y = ∑ i, a i * (Y i * f Y) := by
    simp only [quadratic,Finset.sum_mul,mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  simp only [integral_const_mul]

lemma linear_total (h : S.Optimal d) (c : ℝ) :
    ∑ i, S.speed v i * S.linear v c d i = c*S.h/d * (2*S.gain v) := by
  have he (i) : S.speed v i * S.linear v c d i =
      -(c*S.h/d) * (v i * ∫ Y, Y i * S.shift v Y ∂S.level.law) := by
    unfold speed linear
    have := S.alpha_pos i
    field_simp
  have hs (Y) : quadratic v Y * S.shift v Y =
      S.center v * S.shift v Y - 2*(S.shift v Y)^2 := by unfold shift; ring
  simp_rw [he,← Finset.mul_sum,S.combine v (S.shift_one v),hs]
  have hi := S.level.continuous_int (S.shift_cont v)
  rw [integral_sub (hi.const_mul _) ((S.gain_int v).const_mul _),
    integral_const_mul,integral_const_mul,S.shift_zero v h,gain]
  ring

lemma quadratic_total (d c : ℝ) :
    ∑ i, C.a i * S.quadraticTerm v c d i = -(c*S.h/d)*S.gain v := by
  have he (i) : C.a i * S.quadraticTerm v c d i =
      -(c*S.h/d)/(2*S.r) * (S.w i * ∫ Y, Y i * (S.shift v Y)^2 ∂S.level.law) := by
    rw [quadraticTerm,S.w_eq]
    ring
  simp_rw [he,← Finset.mul_sum,S.combine S.w (S.shift_two v)]
  have ht :
      (∫ Y, quadratic S.w Y * (S.shift v Y)^2 ∂S.level.law) = 2*S.r * S.gain v := by
    rw [gain,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [S.level.support] with Y h
    rw [h.2]
    rfl
  rw [ht,← mul_assoc,div_mul_cancel₀ _ (mul_pos (by norm_num) S.hr).ne']

theorem gain_bound (h : S.Optimal d) :
    2 * S.gain v / S.level.tau ≤ ∑ i, (v i)^2 := by
  have he (c : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) :
      c * (2 * S.gain v / S.level.tau) ≤ ∑ i, (v i)^2 := by
    have hu := S.path_bound v h hc
    rw [Finset.sum_add_distrib,S.linear_total v h,S.quadratic_total] at hu
    have hcal : S.h/d = (S.level.tau)⁻¹ := by
      rw [← S.calibration h]
      have := S.h_pos
      field_simp
    rw [mul_div_assoc c] at hu
    rw [hcal] at hu
    simp only [div_eq_mul_inv]
    linarith only [hu]
  have hl : Tendsto (fun c : ℝ => c * (2*S.gain v/S.level.tau))
      (𝓝[<] 1) (𝓝 (1 * (2*S.gain v/S.level.tau))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  rw [one_mul] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with c hc
  exact he c hc

end Shell
end Ellipsoid
end Subthree.Regular
