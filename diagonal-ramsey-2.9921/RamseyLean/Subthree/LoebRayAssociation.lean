import Subthree.LoebLayerTest

/-! Two layer integrations convert lower ray association to the full test inequality. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}
open Set
variable {S T : Set ℝ}

lemma layers_inter {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫⁻ ω, A.indicator (1 : Ω → ℝ≥0∞) ω * B.indicator 1 ω ∂ν) = ν (A ∩ B) := by
  rw [← lintegral_indicator_one (μ := ν) (ha.inter hb)]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ A <;> simp [Set.indicator,h]

theorem Lower.associated [IsProbabilityMeasure ν] (h : Lower ν X Y)
    (hx : Measurable X) (hy : Measurable Y) :
    Compare.Associated (ν.map fun ω => (X ω,Y ω)) := by
  apply (association_iff hx hy).mpr
  intro f g hf hg hf' hg'
  apply test_upper (H := fun ω => f (X ω)) (hf.comp hx) hy hg hg'
  intro T ht
  have hm := hy ht.ordConnected.measurableSet
  rw [← lintegral_indicator_one (μ := ν) hm,mul_comm]
  simp_rw [mul_comm (f (X _))]
  apply test_upper (measurable_one.indicator hm) hx hf hf'
  intro S hs
  rw [lintegral_indicator_one hm,layers_inter hm (hx hs.ordConnected.measurableSet),mul_comm,
    Set.inter_comm]
  exact h.upper hx hy hs ht

end Subthree.Frob.Loeb
