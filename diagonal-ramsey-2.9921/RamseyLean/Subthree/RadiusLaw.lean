import Subthree.GaussianFrame
import Subthree.GammaPartial
import Subthree.LaplaceUnique

/-! Every nonempty subcollection of Gaussian coordinates has a
rate-one gamma law for the half squared radius. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open Finset ProbabilityTheory

lemma square_laplace {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, exp (-t*(x^2/2)) ∂gaussianReal 0 1) = √(1 / (1+t)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • exp (-t*(x^2/2)) =
      (√(2*π))⁻¹ * exp (-((1+t)/2)*x^2) := by
    simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
      mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian,inv_mul_eq_div,
    ← sqrt_div (by positivity)]
  congr 1
  have := Real.pi_pos
  field_simp

namespace Frame
variable {n : ℕ} (G : Frame n) (s : Finset (Fin n))

lemma measurable_radius : Measurable (G.radius s) := by
  have := G.measW
  unfold radius
  fun_prop

lemma radius_nonneg (w : G.Ω) : 0 ≤ G.radius s w := by
  unfold radius
  positivity

lemma laplace_radius {t : ℝ} (ht : 0 ≤ t) :
    (∫ w, exp (-t*G.radius s w) ∂G.μ) = (1/(1+t)) ^ ((s.card:ℝ)/2) := by
  let f := fun (i : s) (x : ℝ) => exp (-t*(x^2/2))
  have e (w : G.Ω) : exp (-t*G.radius s w) = ∏ i : s, f i (G.W i w) := by
    unfold f radius
    rw [← Finset.sum_coe_sort,Finset.sum_div,Finset.mul_sum,Real.exp_sum]
  have m (i : s) : (∫ w, f i (G.W i w) ∂G.μ) = √(1/(1+t)) := by
    rw [← integral_map (G.measW i).aemeasurable (show AEStronglyMeasurable (f i) _ by
      unfold f; fun_prop),G.standard]
    exact square_laplace ht
  have ind : iIndepFun (fun i : s => G.W i) G.μ :=
    G.independent.precomp (g := fun i : s => i.val) Subtype.val_injective
  simp_rw [e]
  rw [ind.integral_fun_prod_comp (f := f) (fun i => (G.measW i).aemeasurable)
    (by intro i; unfold f; fun_prop)]
  simp only [m,Finset.prod_const,card_univ,Fintype.card_coe,sqrt_eq_rpow]
  rw [← rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem radius_law (hs : 0 < s.card) :
    G.μ.map (G.radius s) = gammaMeasure ((s.card:ℝ)/2) 1 := by
  have hh : 0 < (s.card:ℝ)/2 := by positivity
  have : IsProbabilityMeasure (gammaMeasure ((s.card:ℝ)/2) 1) :=
    isProbabilityMeasure_gammaMeasure hh zero_lt_one
  have hm := (G.measurable_radius s).aemeasurable (μ := G.μ)
  have : IsProbabilityMeasure (G.μ.map (G.radius s)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  apply Laplace.unique _ (GammaLaw.positive_support _)
  · intro k
    rw [integral_map hm (by fun_prop),laplace_radius G s (by positivity),
      GammaLaw.laplace hh (by positivity)]
  · exact (ae_map_iff hm measurableSet_Ici).2 (ae_of_all _ (G.radius_nonneg s))

end Frame

theorem gamma_radial : Radial gammaFamily := by
  intro n G _ s hs p hp
  let u := gammaFamily s.card hs
  have hy := u.support _ hp
  have hc := u.inverse _ hp
  change GammaLaw.cdf ((s.card:ℝ)/2) (u.y p) = p at hc
  constructor
  · refine Integrable.of_bound (by
      have hm := G.measurable_radius s
      change AEStronglyMeasurable (fun w => max (u.y p - G.radius s w) 0) G.μ
      fun_prop) (u.y p) (ae_of_all _ (fun w => ?_))
    change ‖max (u.y p - G.radius s w) 0‖ ≤ u.y p
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (G.radius_nonneg s w)) hy.le
  · let f := fun x => max (u.y p - x) 0
    change (∫ w, f (G.radius s w) ∂G.μ) = _
    rw [← integral_map (G.measurable_radius s).aemeasurable
      (show AEStronglyMeasurable f _ by unfold f; fun_prop),G.radius_law s hs]
    unfold f
    rw [GammaLaw.partial_first (by positivity) hy,hc]
    rfl

end Subthree.Regular
