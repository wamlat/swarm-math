import Subthree.LoebAssociationTest

/-! A nondecreasing linear regression with independent noise gives association. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

def shift (d : ℝ) (w : Plane) : Plane := (w.1,d*w.1+w.2)

theorem associated_shift (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hd : 0 ≤ d) : Compare.Associated ((α.prod β).map (shift d)) := by
  have hs : Measurable (fun w : Plane => d*w.1+w.2) := by fun_prop
  apply (association_iff measurable_fst hs).mpr
  intro f g hf hg hf' hg'
  have hf₁ : Measurable (fun w : Plane => f w.1) := hf.comp measurable_fst
  have hg₁ : Measurable (fun w : Plane => g (d*w.1+w.2)) := hg.comp hs
  have hh : Measurable (fun w : Plane => f w.1 * g (d*w.1+w.2)) := hf₁.mul hg₁
  rw [lintegral_prod _ hf₁.aemeasurable,lintegral_prod_symm _ hg₁.aemeasurable,
    lintegral_prod_symm _ hh.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [← lintegral_const_mul _ hg₁.lintegral_prod_left']
  apply lintegral_mono
  intro y
  exact chebyshev α hf (hg.comp ((measurable_const.mul measurable_id).add measurable_const))
    hf' (fun _ _ h => hg' (add_le_add_left (mul_le_mul_of_nonneg_left h hd) y))

theorem associated_regression [IsProbabilityMeasure ν] (hx : Measurable X) (hy : Measurable Y)
    (hd : 0 ≤ d) (hi : IndepFun X (fun ω => Y ω - d * X ω) ν) :
    Compare.Associated (ν.map fun ω => (X ω,Y ω)) := by
  let V (ω : Ω) := Y ω - d * X ω
  have hv : Measurable V := hy.sub (measurable_const.mul hx)
  have ht := associated_shift (ν.map X) (ν.map V) hd
  rw [← hi.map_prod_eq_prod_map_map hx.aemeasurable hv.aemeasurable,
    Measure.map_map (by unfold shift; fun_prop) (hx.prodMk hv)] at ht
  simpa only [Function.comp_def,shift,V,add_sub_cancel] using ht

end Subthree.Frob.Loeb
