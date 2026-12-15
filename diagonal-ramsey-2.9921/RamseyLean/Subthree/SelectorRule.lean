import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditioning a randomized selector on a measurable statistic.
The rule can be transferred to any sample space with the same law. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

structure Rule (A : Type) [MeasurableSpace A] where
  K : A → ℝ
  meas : Measurable K
  bound : ∀ x, K x ∈ Icc (0:ℝ) 1

namespace Rule
variable {Ω A B : Type} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure Ω} {ν : Measure B}

theorem condition [IsFiniteMeasure μ] {H : Ω → ℝ} (hi : Integrable H μ)
    (hb : ∀ᵐ w ∂μ, 0 ≤ H w ∧ H w ≤ 1) {X : Ω → A} (hm : Measurable X) :
    ∃ r : Rule A, ∀ f : A → ℝ, Measurable f → Integrable (fun w => H w * f (X w)) μ →
      (∫ w, r.K (X w) * f (X w) ∂μ) = ∫ w, H w * f (X w) ∂μ := by
  let m := MeasurableSpace.comap X mA
  have hle : m ≤ mΩ := hm.comap_le
  have hc : StronglyMeasurable[m] (μ[H|m]) := stronglyMeasurable_condExp
  obtain ⟨k,hk,he⟩ := hc.measurable.exists_eq_measurable_comp (f := X)
  let r : Rule A := ⟨fun x => max 0 (min 1 (k x)),by fun_prop,
    fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  have hl : 0 ≤ᵐ[μ] μ[H|m] := condExp_nonneg (hb.mono (fun w hw => hw.1))
  have hu := condExp_mono (m := m) hi (integrable_const (1:ℝ)) (hb.mono (fun w hw => hw.2))
  rw [condExp_const hle] at hu
  have hr : r.K ∘ X =ᵐ[μ] μ[H|m] := by
    rw [he] at hl hu ⊢
    filter_upwards [hl,hu] with w hw ht
    change max 0 (min 1 (k (X w))) = k (X w)
    exact congrArg (max 0) (min_eq_right ht) |>.trans (max_eq_right hw)
  use r
  intro f hf hfi
  have hX : Measurable[m] X := Measurable.of_comap_le le_rfl
  have hv : StronglyMeasurable[m] (f ∘ X) := (hf.comp hX).stronglyMeasurable
  have hmul := condExp_mul_of_stronglyMeasurable_right (f := H) hv hfi hi
  have hcon : (fun w => r.K (X w) * f (X w)) =ᵐ[μ] μ[H * (f ∘ X)|m] := by
    filter_upwards [hr,hmul] with w hw ht
    exact (congrArg (· * f (X w)) hw).trans ht.symm
  exact (integral_congr_ae hcon).trans (integral_condExp hle)

lemma transport (r : Rule A) {X : Ω → A} {Y : B → A} (hX : Measurable X)
    (hY : Measurable Y) (he : μ.map X = ν.map Y) (f : A → ℝ) (hf : Measurable f) :
    (∫ w, r.K (Y w) * f (Y w) ∂ν) = ∫ w, r.K (X w) * f (X w) ∂μ := by
  have hm : Measurable (fun x => r.K x * f x) := r.meas.mul hf
  rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hX.aemeasurable hm.aestronglyMeasurable,he]

lemma finite_mul (r : Rule A) {X : Ω → A} (hx : Measurable X)
    {f : Ω → ℝ} (hf : Integrable f μ) : Integrable (fun w => r.K (X w) * f w) μ := by
  refine hf.mono ((r.meas.comp hx).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (r.bound _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (r.bound _).2

end Rule
end Subthree.Regular
