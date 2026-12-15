import Subthree.GammaCouple

/-! Exact second moments for the normal and the coupled standardized
gamma variable, with no limiting argument. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory

lemma Normal.second : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] using h

namespace GammaLaw
variable {s : ℝ}

lemma moment (hs : 0 < s) (n : ℕ) :
    (∫ x, x^n ∂gammaMeasure s 1) = Gamma (s+n) / Gamma s := by
  rw [weighted hs,Gamma_eq_integral (by positivity : 0 < s + n),← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [weight,show s + n - 1 = s-1+n by ring,rpow_add (mem_Ioi.mp hx),rpow_natCast]
  ring

lemma mean (hs : 0 < s) : (∫ x, x ∂gammaMeasure s 1) = s := by
  simpa only [pow_one,Nat.cast_one,Gamma_add_one hs.ne',
    mul_div_cancel_right₀ _ (Gamma_pos_of_pos hs).ne'] using moment hs 1

lemma second (hs : 0 < s) : (∫ x, x^2 ∂gammaMeasure s 1) = (s+1)*s := by
  rw [moment hs,Nat.cast_ofNat,show s + 2 = s+1+1 by ring,
    Gamma_add_one (by positivity : s+1 ≠ 0),Gamma_add_one hs.ne',← mul_assoc,
    mul_div_cancel_right₀ _ (Gamma_pos_of_pos hs).ne']

lemma variance (hs : 0 < s) : (∫ x, (s-x)^2 ∂gammaMeasure s 1) = s := by
  have : IsProbabilityMeasure (gammaMeasure s 1) := isProbabilityMeasure_gammaMeasure hs zero_lt_one
  have h₁ : Integrable (fun x => x) (gammaMeasure s 1) :=
    Integrable.of_integral_ne_zero ((mean hs).trans_ne hs.ne')
  have h₂ : Integrable (fun x => x^2) (gammaMeasure s 1) :=
    Integrable.of_integral_ne_zero ((second hs).trans_ne (by positivity))
  simp_rw [show ∀ x : ℝ, (s-x)^2 = (s^2 - (2*s)*x) + x^2 by intro; ring]
  have h₃ : Integrable (fun x => s^2 - 2*s*x) (gammaMeasure s 1) :=
    (integrable_const _).sub (h₁.const_mul _)
  rw [integral_add h₃ h₂,
    integral_sub (integrable_const _) (h₁.const_mul _),
    integral_const_mul,mean hs,second hs,integral_const]
  simp
  ring

def scaleAt (a x : ℝ) := (1-a^2*x)/a

lemma unit (hs : 0 < s) {a : ℝ} (he : a^2 = s⁻¹) :
    (∫ x, (scaleAt a x)^2 ∂gammaMeasure s 1) = 1 := by
  have hv (x : ℝ) : (scaleAt a x)^2 = (s-x)^2/s := by
    rw [scaleAt,div_pow,he]
    field_simp
  simp_rw [hv]
  rw [integral_div,variance hs,div_self hs.ne']

end GammaLaw

namespace Coupling
open GammaLaw

def shape (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)/2

lemma positive (n : ℕ) : 0 < shape n := by unfold shape; positivity

lemma scale_inv (n : ℕ) : (scale (n+1))^2 = (shape n)⁻¹ := by
  rw [scale_sq (Nat.succ_pos _),shape,inv_div]

def proxy (n : ℕ) (x : ℝ) := scaleAt (scale (n+1)) (fromNormal (positive n) x)

lemma measurable (n : ℕ) : Measurable (proxy n) := by
  have := from_measurable (positive n)
  unfold proxy scaleAt
  fun_prop

lemma limit (x : ℝ) : Tendsto (fun n => proxy n x) atTop (𝓝 x) := by
  have h := Family.quantiles gammaFamily normalBell (Normal.mass (-x))
  change Tendsto (fun n => proxy n x) atTop (𝓝 (-Normal.z (Normal.C (-x)))) at h
  rwa [Normal.z_left,neg_neg] at h

lemma second (n : ℕ) : (∫ x, (proxy n x)^2 ∂gaussianReal 0 1) = 1 := by
  have h := unit (positive n) (scale_inv n)
  rw [← forward (positive n),integral_map (from_measurable _).aemeasurable (by
    unfold scaleAt; fun_prop)] at h
  exact h

end Coupling
end Subthree.Regular
