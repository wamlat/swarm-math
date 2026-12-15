import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Subthree.Bell

/-! Standard normal quantiles and polynomially weighted density
values, including their limits at the two endpoints. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory
namespace Normal

def C (x : ℝ) := cdf (gaussianReal 0 1) x
def D (x : ℝ) := gaussianPDFReal 0 1 x

lemma positive (x : ℝ) : 0 < D x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma de (x : ℝ) : HasDerivAt D (-x * D x) x := by
  have he : D = fun t => (√(2*π))⁻¹ * exp (-(t^2)/2) := by
    ext; simp [D,gaussianPDFReal]
  rw [he]
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul (√(2*π))⁻¹) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

lemma integral (x : ℝ) : C x = ∫ t in Iic x, D t := by
  rw [C,cdf_eq_real,measureReal_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rfl

lemma dc (x : ℝ) : HasDerivAt C (D x) x := by
  have hi : Integrable D := integrable_gaussianPDFReal _ _
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun t => (de t).continuousAt
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) hi.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : C = fun t => (∫ u in (0:ℝ)..t, D u) + C 0 := by
    ext t
    rw [integral t,integral 0,← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn
      hi.integrableOn,sub_add_cancel]
  rw [he]
  exact h.add_const _

lemma strict : StrictMono C := strictMono_of_deriv_pos (fun x => by
  rw [(dc x).deriv]; exact positive x)

lemma mass (x : ℝ) : C x ∈ Ioo (0:ℝ) 1 :=
  ⟨(cdf_nonneg (gaussianReal 0 1) (x-1)).trans_lt (strict (by linarith : x-1 < x)),
   (strict (by linarith : x < x+1)).trans_le (cdf_le_one (gaussianReal 0 1) (x+1))⟩

lemma exists_point {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : ∃ x : ℝ, C x = p := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (gt_mem_nhds hp.1)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds hp.2)).exists
  change C a < p at ha
  change p < C b at hb
  have hc : Continuous C := continuous_iff_continuousAt.mpr fun t => (dc t).continuousAt
  obtain ⟨x,_,he⟩ := intermediate_value_Ioo (strict.lt_iff_lt.mp (ha.trans hb)).le
    hc.continuousOn (show p ∈ Ioo (C a) (C b) from ⟨ha,hb⟩)
  exact ⟨x,he⟩

def z (p : ℝ) := if h : p ∈ Ioo (0:ℝ) 1 then (exists_point h).choose else 0
def phi (p : ℝ) := if p ∈ Ioo (0:ℝ) 1 then D (z p) else 0

variable {p : ℝ}

lemma inv (hp : p ∈ Ioo (0:ℝ) 1) : C (z p) = p := by
  simpa only [z,hp,↓reduceDIte] using (exists_point hp).choose_spec

lemma val (hp : p ∈ Ioo (0:ℝ) 1) : phi p = D (z p) := by simp [phi,hp]

lemma lt (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) : z p < x ↔ p < C x := by
  rw [← strict.lt_iff_lt,inv hp]

lemma gt (hp : p ∈ Ioo (0:ℝ) 1) (x : ℝ) : x < z p ↔ C x < p := by
  rw [← strict.lt_iff_lt,inv hp]

lemma continuous (hp : p ∈ Ioo (0:ℝ) 1) : ContinuousAt z p := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    filter_upwards [Ioo_mem_nhds hp.1 hp.2,lt_mem_nhds ((gt hp x).mp hx)] with q hq he
    exact (gt hq x).mpr he
  · intro x hx
    filter_upwards [Ioo_mem_nhds hp.1 hp.2,gt_mem_nhds ((lt hp x).mp hx)] with q hq he
    exact (lt hq x).mpr he

lemma dz (hp : p ∈ Ioo (0:ℝ) 1) : HasDerivAt z (1/phi p) p := by
  rw [one_div,val hp]
  refine HasDerivAt.of_local_left_inverse (continuous hp) (dc _) (positive _).ne' ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
  exact inv hq

lemma dphi (hp : p ∈ Ioo (0:ℝ) 1) : HasDerivAt phi (-z p) p := by
  have h := (de (z p)).comp p (dz hp)
  rw [val hp,one_div,mul_assoc,mul_inv_cancel₀ (positive _).ne',mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
  exact val hq


lemma lower : Tendsto z (𝓝[>] 0) atBot := by
  refine tendsto_atBot.mpr (fun x => ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (mass x).1)] with p hp he
  exact ((lt ⟨hp,he.trans (mass x).2⟩ x).2 he).le

lemma upper : Tendsto z (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr (fun x => ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (mass x).2)] with p hp he
  exact ((gt ⟨(mass x).1.trans he,hp⟩ x).2 he).le

lemma weighted_limit (n : ℕ) {l : Filter ℝ}
    (hv : ∀ᶠ p in l, p ∈ Ioo (0:ℝ) 1)
    (hz : Tendsto (fun p => (z p)^2) l atTop) :
    Tendsto (fun p => phi p * (z p)^n) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((n:ℝ)/2) (1/2) (by norm_num)).comp hz).const_mul (√(2*π))⁻¹
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hv] with p hp
  have he : ((z p)^2) ^ ((n:ℝ)/2) = |z p|^n := by
    rw [← sq_abs,← Real.rpow_natCast_mul (abs_nonneg _) 2,
      show (↑(2:ℕ):ℝ) * ((n:ℝ)/2) = n by push_cast; ring,Real.rpow_natCast]
  rw [Real.norm_eq_abs,abs_mul,val hp,abs_of_pos (positive _),abs_pow]
  dsimp only [Function.comp_apply,D,gaussianPDFReal]
  rw [he,NNReal.coe_one,mul_one,mul_one,sub_zero,
    show -(1/2:ℝ) * z p ^ 2 = -(z p ^ 2)/2 by ring]
  ring

theorem extension (n : ℕ) : ContinuousOn (fun x => phi x * (z x)^n) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · subst x
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    simp only [show phi 0 = 0 by simp [phi],zero_mul]
    apply weighted_limit
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)] with p hp h1
      exact ⟨hp,h1⟩
    · simpa only [Function.comp_def,neg_sq] using
        (tendsto_pow_atTop (n := 2) (by decide)).comp (tendsto_neg_atBot_atTop.comp lower)
  rcases hx.2.eq_or_lt with h'|h'
  · subst x
    apply ContinuousWithinAt.mono _ Icc_subset_Iic_self
    rw [← continuousWithinAt_Iio_iff_Iic]
    unfold ContinuousWithinAt
    simp only [show phi 1 = 0 by simp [phi],zero_mul]
    apply weighted_limit
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds zero_lt_one)] with p hp h0
      exact ⟨h0,hp⟩
    · exact (tendsto_pow_atTop (n := 2) (by decide)).comp upper
  exact ((dphi ⟨h,h'⟩).continuousAt.mul ((continuous ⟨h,h'⟩).pow n)).continuousWithinAt

end Normal

def normalBell : Bell where
  z := Normal.z
  ϕ := Normal.phi
  pos := by
    intro x hx
    rw [Normal.val hx]
    exact Normal.positive _
  left := by simp [Normal.phi]
  right := by simp [Normal.phi]
  c0 := by simpa using Normal.extension 0
  c1 := by simpa using Normal.extension 1
  c2 := Normal.extension 2
  dz _ := Normal.dz
  de _ := Normal.dphi

end Subthree.Regular
