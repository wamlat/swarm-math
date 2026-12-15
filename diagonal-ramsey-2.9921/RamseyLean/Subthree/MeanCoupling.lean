import Subthree.StandardGamma

/-! Uniform integrability upgrades the quantile convergence to
mean absolute error. The last statement lives on the gamma space. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory
namespace Coupling
open GammaLaw

lemma unit_integrable {g : ℝ → ℝ} (hg : (∫ x, g x ^ 2 ∂gaussianReal 0 1) = 1) :
    Integrable (fun x => g x ^ 2) (gaussianReal 0 1) :=
  Integrable.of_integral_ne_zero (hg.trans_ne one_ne_zero)

lemma finite (n : ℕ) : Integrable (fun x => |proxy n x - x|) (gaussianReal 0 1) := by
  have hi := ((memLp_two_iff_integrable_sq (measurable n).aestronglyMeasurable).mpr
    (unit_integrable (second n))).integrable (by norm_num)
  have hj := ((memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
    (unit_integrable Normal.second)).integrable (by norm_num)
  exact (hi.sub hj).abs

def clip (r : ℝ) (n : ℕ) (x : ℝ) := min |proxy n x - x| r

lemma bounded {r : ℝ} (hr : 0 < r) (n : ℕ) (x : ℝ) : ‖clip r n x‖ ≤ r := by
  rw [clip,Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) hr.le)]
  exact min_le_right _ _

lemma meas (r : ℝ) (n : ℕ) : Measurable (clip r n) := by
  have := measurable n
  unfold clip
  fun_prop

lemma truncated {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ x, clip r n x ∂gaussianReal 0 1) atTop (𝓝 0) := by
  have hl (x : ℝ) : Tendsto (fun n => clip r n x) atTop (𝓝 (0:ℝ)) := by
    simpa only [clip,sub_self,abs_zero,min_eq_left hr.le] using
      ((limit x).sub (tendsto_const_nhds (x := x))).abs.min (tendsto_const_nhds (x := r))
  simpa using tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := clip r) (f := fun _ => 0) (fun _ => r)
    (fun n => (meas _ _).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (bounded hr n)) (ae_of_all _ hl)

lemma split_bound {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |x-y| ≤ min |x-y| δ⁻¹ + 2*δ*(x^2+y^2) := by
  rcases le_or_gt |x-y| δ⁻¹ with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h.le]
  have hs : |x-y|^2 ≤ 2*(x^2+y^2) := by rw [sq_abs]; nlinarith [sq_nonneg (x+y)]
  have hm := mul_le_mul_of_nonneg_left (inv_lt_iff_one_lt_mul₀ hδ |>.mp h).le (abs_nonneg (x-y))
  linarith only [hm,mul_le_mul_of_nonneg_left hs hδ.le,(inv_pos.mpr hδ).le]

lemma error {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (∫ x, |proxy n x - x| ∂gaussianReal 0 1) ≤
      (∫ x, clip δ⁻¹ n x ∂gaussianReal 0 1) + 4*δ := by
  have hc : Integrable (clip δ⁻¹ n) (gaussianReal 0 1) :=
    Integrable.of_bound (meas _ _).aestronglyMeasurable _
      (ae_of_all _ (bounded (inv_pos.mpr hδ) n))
  have hi := unit_integrable (second n)
  have hj := unit_integrable Normal.second
  have hk : Integrable (fun x => proxy n x^2 + x^2) (gaussianReal 0 1) := hi.add hj
  have hl := hc.add (hk.const_mul (2*δ))
  have h : (∫ x, |proxy n x - x| ∂gaussianReal 0 1) ≤
      ∫ x, clip δ⁻¹ n x + 2*δ*(proxy n x^2 + x^2) ∂gaussianReal 0 1 :=
    integral_mono (finite n) hl (fun x => split_bound hδ _ _)
  rw [integral_add hc (hk.const_mul _),integral_const_mul,integral_add hi hj,second,
    Normal.second] at h
  linarith


theorem mean_limit :
    Tendsto (fun n => ∫ x, |proxy n x - x| ∂gaussianReal 0 1) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg (fun _ => abs_nonneg _)),?_⟩
  intro ε hε
  have hd : 0 < ε/8 := by positivity
  filter_upwards [(truncated (inv_pos.mpr hd)).eventually (gt_mem_nhds (half_pos hε))]
    with n hn
  exact (error hd n).trans_lt (by linarith)

def gap (n : ℕ) (r : ℝ) :=
  |scaleAt (scale (n+1)) r - toNormal (shape n) r|

lemma gap_measurable (n : ℕ) : Measurable (gap n) := by
  have := to_measurable (positive n)
  unfold gap scaleAt
  fun_prop

lemma pullback (n : ℕ) : gap n ∘ fromNormal (positive n) = fun x => |proxy n x - x| := by
  ext
  rw [Function.comp_apply,gap,recover]
  rfl

lemma gap_finite (n : ℕ) : Integrable (gap n) (gammaMeasure (shape n) 1) := by
  rw [← forward (positive n),integrable_map_measure
    (gap_measurable n).aestronglyMeasurable (from_measurable _).aemeasurable,pullback]
  exact finite n

theorem error_limit :
    Tendsto (fun n => ∫ r, gap n r ∂gammaMeasure (shape n) 1) atTop (𝓝 0) := by
  refine mean_limit.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← forward (positive n),integral_map (from_measurable _).aemeasurable
    (gap_measurable n).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x => congrFun (pullback n).symm x)

end Coupling
end Subthree.Regular
