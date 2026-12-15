import Subthree.StripRule

/-! The corrected strip integrates continuous radial tests by ordinary
oriented interval integration. -/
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

lemma step_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u in Ioi (0:ℝ), (step b u - step a u) * f u) = ∫ u in a..b, f u := by
  have hi {z : ℝ} (hz : 0 < z) :
      Integrable ((Iic z).indicator f) (volume.restrict (Ioi (0:ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic,inter_comm]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp (hf.intervalIntegrable _ _)
  have he (z u : ℝ) : step z u * f u = (Iic z).indicator f u := by
    by_cases h : u ≤ z <;> simp [step,h]
  simp_rw [sub_mul,he]
  rw [integral_sub (hi hb) (hi ha),setIntegral_indicator measurableSet_Iic,
    setIntegral_indicator measurableSet_Iic,
    ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 b)
      (hf.intervalIntegrable 0 a),
    intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le ha.le]
  rfl

lemma strip_integral {p : Fin m → ℝ} (hp : 0 < S.endAt v e p)
    (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u in Ioi (0:ℝ), C.rho p u * (S.strip v c e p u * f u)) =
      c * (C.rho p S.r * ∫ u in S.r..S.endAt v e p, f u) := by
  rw [← step_diff S.hr hp hf,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hh := C.rho_pos p (mem_Ioi.mp hu)
  unfold strip
  field_simp

lemma strip_constant {p : Fin m → ℝ} (hp : 0 < S.endAt v e p) (c : ℝ) :
    (∫ u in Ioi (0:ℝ), C.rho p u * S.strip v c e p u) =
      c * (C.rho p S.r * (e * S.shift v (S.Y p))) := by
  simpa only [mul_one,intervalIntegral.integral_const,smul_eq_mul,endAt,
    add_sub_cancel_left] using S.strip_integral v hp c (f := fun _ => 1) continuous_const

def pulse (e : ℝ) (Y : Fin m → ℝ) :=
  e * S.shift v Y + e^2/(2*S.r) * (S.shift v Y)^2

lemma strip_square {p : Fin m → ℝ} (hp : 0 < S.endAt v e p) (c : ℝ) (i : Fin m) :
    (∫ u in Ioi (0:ℝ), C.rho p u * (S.strip v c e p u * (2*u*p i/C.a i))) =
      c * (C.rho p S.r * (S.square p i * S.pulse v e (S.Y p))) := by
  have he (u : ℝ) : 2*u*p i/C.a i = u*(2*p i/C.a i) := by ring
  simp_rw [he]
  rw [S.strip_integral v hp c (f := fun u => u * (2*p i/C.a i)) (by fun_prop),
    intervalIntegral.integral_mul_const,integral_id]
  congr 2
  unfold square pulse endAt
  have := S.hr
  field_simp
  ring

end Shell
end Ellipsoid
end Subthree.Regular
