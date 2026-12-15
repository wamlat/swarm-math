import Subthree.BlockFraction
import Subthree.SurfaceEqual

/-! An explicit tilted law on the level set. Starting from
squared Gaussian proportions, reweight by the Gaussian density at
the level and normalize. All samples are vectors of squares. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}

structure Level (w : Fin m → ℝ) where
  size : 0 < m
  pos : ∀ i, 0 < w i
  z : ℝ
  height : 0 < z

namespace Level
variable (L : Level w)

def point (x : Fin m → ℝ) (i : Fin m) := L.z * ratio i x / w i

def weight (x : Fin m → ℝ) := exp (-(∑ i, L.point x i)/2)
def raw := ((stdLaw (Fin m)).withDensity (fun x => ENNReal.ofReal (L.weight x))).map L.point
def law := (L.raw univ)⁻¹ • L.raw

lemma meas : Measurable L.point :=
  Measurable.of_eval fun i => (measurable_const.mul (ratio_meas i)).div_const _

lemma measurable_weight : Measurable L.weight := by
  have h := L.meas
  unfold weight
  fun_prop

lemma positive (x) : 0 < L.weight x := exp_pos _

lemma nonneg (x i) : 0 ≤ L.point x i :=
  div_nonneg (mul_nonneg L.height.le (ratio_bound _ _).1) (L.pos _).le

lemma bounded (x) : L.weight x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => L.nonneg x i)) (by norm_num))

lemma mass : 0 < L.raw univ ∧ L.raw univ < ∞ := by
  have hi : Integrable L.weight (stdLaw (Fin m)) := by
    apply Integrable.of_bound L.measurable_weight.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (L.positive x)]
    exact L.bounded x
  have hn := ae_of_all (stdLaw (Fin m)) (fun x => (L.positive x).le)
  have hp : 0 < ∫ x, L.weight x ∂stdLaw (Fin m) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) (fun he => ?_)
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm).exists
    exact (L.positive x).ne' hx
  rw [raw,Measure.map_apply L.meas MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩

instance probability : IsProbabilityMeasure L.law where
  measure_univ := by
    rw [law,Measure.smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel L.mass.1.ne' L.mass.2.ne]

theorem integral {f : (Fin m → ℝ) → ℝ} (hf : Measurable f) :
    (∫ Y, f Y ∂L.law) = ((L.raw univ)⁻¹).toReal *
      ∫ x, L.weight x * f (L.point x) ∂stdLaw (Fin m) := by
  rw [law,integral_smul_measure,raw,integral_map L.meas.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul L.measurable_weight.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (L.positive _).le,smul_eq_mul]

lemma support : ∀ᵐ Y ∂L.law, (∀ i, 0 < Y i) ∧ quadratic w Y = L.z := by
  have h : ∀ᵐ Y ∂L.raw, (∀ i, 0 < Y i) ∧ quadratic w Y = L.z := by
    refine (ae_map_iff L.meas.aemeasurable ?_).mpr ?_
    · unfold quadratic; measurability
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [at_pos] with x hx
    let i : Fin m := ⟨0,L.size⟩
    have hR := (hx i).trans_le (energy_bound i x)
    refine ⟨fun j => div_pos (mul_pos L.height (div_pos (hx j) hR)) (L.pos _),?_⟩
    have he (j) : w j * L.point x j = L.z * (energyAt j x / energy x) :=
      mul_div_cancel₀ _ (L.pos _).ne'
    unfold quadratic
    simp_rw [he,← Finset.mul_sum,← Finset.sum_div,sum_at,div_self hR.ne',mul_one]
  rw [ae_iff] at h ⊢
  rw [law,Measure.smul_apply,h,smul_zero]

end Level
end Subthree.Regular
