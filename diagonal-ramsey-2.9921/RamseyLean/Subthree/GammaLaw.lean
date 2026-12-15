import Subthree.InverseCDF
import Subthree.RankPrice
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The exact gamma functions in the finite rank tests. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

namespace GammaLaw
variable {s x : ℝ}

def weight (s x : ℝ) := exp (-x) * x ^ (s-1)
def cdf (s x : ℝ) := (∫ t in (0:ℝ)..x, weight s t) / Gamma s
def flux (s x : ℝ) := exp (-x) * x ^ s / (s * Gamma s)

lemma finite (hs : 0 < s) : IntegrableOn (weight s) (Ioi 0) :=
  GammaIntegral_convergent hs

lemma local_int (hs : 0 < s) (hx : 0 ≤ x) :
    IntervalIntegrable (weight s) volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
    ((finite hs).mono_set Ioc_subset_Ioi_self)

lemma derivative (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (cdf s) (weight s x / Gamma s) x := by
  have hm : Measurable (weight s) := by unfold weight; fun_prop
  have hc : ContinuousAt (weight s) x :=
    (continuousAt_id.neg.rexp).mul (continuousAt_rpow_const _ _ (.inl hx.ne'))
  exact (intervalIntegral.integral_hasDerivAt_right (local_int hs hx.le)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc).div_const _

lemma cont (hs : 0 < s) : ContinuousOn (cdf s) (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with h|h
  · subst x
    have h₁ := intervalIntegral.continuousWithinAt_primitive
      (a := 0) (b₁ := 0) (b₂ := 1) (b₀ := 0) (μ := volume) (f := weight s)
      (by simp) (by simpa using local_int hs zero_le_one)
    exact (h₁.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)).div_const _
  exact (derivative hs h).continuousAt.continuousWithinAt

lemma zero (s : ℝ) : cdf s 0 = 0 := by simp [cdf]

def distribution (hs : 0 < s) : PositiveCDF where
  P := cdf s
  zero := zero s
  cont := cont hs
  strict := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (cont hs)
    rw [interior_Ici]
    intro x hx
    have h := mem_Ioi.mp hx
    rw [(derivative hs h).deriv]
    exact div_pos (mul_pos (exp_pos _) (rpow_pos_of_pos h _)) (Gamma_pos_of_pos hs)
  top := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 (finite hs) tendsto_id
    rw [show (∫ x in Ioi (0:ℝ), weight s x) = Gamma s from (Gamma_eq_integral hs).symm] at h
    unfold cdf
    simpa only [id_eq,div_self (Gamma_pos_of_pos hs).ne'] using h.div_const (Gamma s)

lemma flux_zero (hs : 0 < s) : flux s 0 = 0 := by simp [flux,zero_rpow hs.ne']

lemma flux_pos (hs : 0 < s) (hx : 0 < x) : 0 < flux s x :=
  div_pos (mul_pos (exp_pos _) (rpow_pos_of_pos hx _)) (mul_pos hs (Gamma_pos_of_pos hs))

lemma flux_cont (hs : 0 < s) : Continuous (flux s) :=
  (continuous_id.neg.rexp.mul (continuous_rpow_const hs.le)).div_const _

lemma flux_limit (s : ℝ) : Tendsto (flux s) atTop (𝓝 0) := by
  unfold flux
  simpa only [neg_mul,one_mul,mul_comm ( _ ^ s : ℝ) _,zero_div] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 zero_lt_one).div_const (s * Gamma s)


lemma flux_derivative (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (flux s) ((1-x/s) * (weight s x / Gamma s)) x := by
  have h := (((hasDerivAt_id' x).neg.exp).mul
    (hasDerivAt_rpow_const (p := s) (.inl hx.ne'))).div_const (s * Gamma s)
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  rw [weight,rpow_sub_one hx.ne']
  have := Gamma_pos_of_pos hs
  field_simp
  ring

lemma relation (hs : 0 < s) (hx : 0 < x) :
    weight s x / Gamma s = flux s x / (s⁻¹*x) := by
  have := Gamma_pos_of_pos hs
  rw [weight,flux,rpow_sub_one hx.ne']
  field_simp

def data {a : ℝ} (ha : 0 < a) (hs : 0 < s) (he : a^2 = s⁻¹) : GammaData a where
  pos := ha
  P := cdf s
  Q := flux s
  y := (distribution hs).y
  flux _ := flux_pos hs
  cdf := by
    intro x hx
    rw [he,← relation hs hx]
    exact derivative hs hx
  diff := by
    intro x hx
    rw [he,← relation hs hx,inv_mul_eq_div]
    exact flux_derivative hs hx
  support _ hp := ((distribution hs).inv hp).1
  inverse _ hp := ((distribution hs).inv hp).2
  continuous _ hp := (distribution hs).continuous hp
  cont := (distribution hs).extend (flux_zero hs)
    (by simpa only [flux_zero hs] using ((flux_cont hs).continuousWithinAt
      (s := Ioi 0) (x := 0)).tendsto) (flux_limit s)
    (fun _ _ => (flux_cont hs).continuousAt)
  left := by simp [PositiveCDF.y,flux_zero hs]
  right := by simp [PositiveCDF.y,flux_zero hs]

end GammaLaw

def gammaFamily : Family := fun m hm =>
  GammaLaw.data (s := (m:ℝ)/2) (by unfold scale; positivity) (by positivity)
    (by rw [scale_sq hm,inv_div])

end Subthree.Regular
