import Subthree.LoebGaussianPair

/-! Averaging an increasing test against an independent translation preserves monotonicity. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}
variable {α β : Measure Plane}

theorem test_iff [IsFiniteMeasure α] : Compare.Associated α ↔
    ∀ f g : ℝ → ℝ≥0∞, Measurable f → Measurable g → Monotone f → Monotone g →
      (∫⁻ x, f x.1 ∂α) * (∫⁻ x, g x.2 ∂α) ≤ ∫⁻ x, f x.1 * g x.2 ∂α := by
  simpa only [Prod.mk.eta,Measure.map_id'] using
    (association_iff (ν := α) measurable_fst measurable_snd)

def translate (α : Measure Plane) (pr : Plane → ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ x, f (t + pr x) ∂α

lemma translate_mono (α : Measure Plane) (pr : Plane → ℝ) (h : Monotone f) :
    Monotone (translate α pr f) :=
  fun _ _ hst => lintegral_mono fun x => h (add_le_add_left hst (pr x))

lemma translate_meas (α : Measure Plane) [IsFiniteMeasure α] {pr : Plane → ℝ}
    (hpr : Measurable pr) (h : Measurable f) : Measurable (translate α pr f) := by
  have hm : Measurable (fun w : ℝ × Plane => f (w.1 + pr w.2)) :=
    h.comp (measurable_fst.add (hpr.comp measurable_snd))
  exact hm.lintegral_prod_right'

lemma translate_integral (α β : Measure Plane) [IsFiniteMeasure β] {pr : Plane → ℝ}
    (hpr : Measurable pr) (h : Measurable f) :
    (∫⁻ w, f (pr w.1 + pr w.2) ∂α.prod β) = ∫⁻ x, translate β pr f (pr x) ∂α := by
  apply lintegral_prod
  exact (h.comp ((hpr.comp measurable_fst).add (hpr.comp measurable_snd))).aemeasurable

end Subthree.Frob.Loeb
