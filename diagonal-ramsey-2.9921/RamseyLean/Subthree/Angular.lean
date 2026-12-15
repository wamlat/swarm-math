import Subthree.TiltEquation

/-! Put B = sin² θ, with density proportional to cos^k θ on
0 < θ < π/2. This is the beta law with shapes 1/2 and (k+1)/2.
Using the angle avoids endpoint singularities at k = 0. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

open scoped ENNReal
namespace Angular

def base := volume.restrict (Ioo (0:ℝ) (π/2))
def B (x : ℝ) := sin x ^ 2
def weight (k : ℕ) (x : ℝ) := ENNReal.ofReal (cos x^k)
def raw (k : ℕ) := (base.withDensity (weight k)).map B
def law (k : ℕ) := (raw k univ)⁻¹ • raw k

def U (k j : ℕ) (s x : ℝ) := cos x^k * term j s (B x)

lemma inside : ∀ᵐ x ∂base, x ∈ Ioo (0:ℝ) (π/2) :=
  ae_restrict_mem measurableSet_Ioo

lemma cos_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hx.1,hx.2⟩

lemma B_meas : Measurable B := by unfold B; fun_prop

theorem formula (k j : ℕ) (s : ℝ) :
    M (raw k) j s = ∫ x, U k j s x ∂base := by
  unfold M raw
  rw [integral_map B_meas.aemeasurable (meas _ _),
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (weight k) by unfold weight; fun_prop)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [inside] with x hx
  simp only [weight,ENNReal.toReal_ofReal (pow_nonneg (cos_pos hx).le k),smul_eq_mul,U]

theorem mass (k : ℕ) : 0 < raw k univ ∧ raw k univ < ∞ := by
  rw [← ENNReal.toReal_pos_iff,← measureReal_def]
  have hh : M (raw k) 0 0 = (raw k).real univ := by
    simp [M,term,integral_const]
  rw [← hh,formula]
  simp only [U,term,pow_zero,neg_zero,zero_mul,exp_zero,mul_one]
  have hi : Integrable (fun x => cos x ^ k) base := by
    exact (continuous_cos.pow k).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ x ∂base, 0 < cos x ^ k :=
    inside.mono (fun x hx => pow_pos (cos_pos hx) k)
  apply lt_of_le_of_ne (integral_nonneg_of_ae (hn.mono fun _ h => h.le))
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae (hn.mono fun _ h => h.le) hi).mp hz.symm
  have : NeZero base := ⟨by
    rw [base,Ne,Measure.restrict_eq_zero,Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr pi_div_two_pos).ne'⟩
  obtain ⟨x,hx,hx'⟩ := (hn.and he).exists
  exact hx.ne' hx'

instance prob (k : ℕ) : IsProbabilityMeasure (law k) where
  measure_univ := by
    rw [law,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
      (mass k).1.ne' (mass k).2.ne]

lemma supported (k : ℕ) : Supported (law k) := by
  have h : Supported (raw k) := by
    apply (ae_map_iff B_meas.aemeasurable measurableSet_Ioo).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [inside] with x hx
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos))
    exact ⟨sq_pos_of_pos hs,by unfold B; linarith only [sin_sq_add_cos_sq x,sq_pos_of_pos (cos_pos hx)]⟩
  unfold Supported at h ⊢
  rw [ae_iff] at h ⊢
  rw [law,Measure.smul_apply,h,smul_zero]

theorem moment (k j : ℕ) (s : ℝ) :
    M (law k) j s = ((raw k univ)⁻¹).toReal * ∫ x in (0:ℝ)..π/2, U k j s x := by
  unfold law
  rw [M,integral_smul_measure,smul_eq_mul,← M,formula,base,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,intervalIntegral.integral_of_le pi_div_two_pos.le]

end Angular
end Subthree.Regular.Tilt
