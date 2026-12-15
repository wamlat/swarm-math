import Subthree.LoebLowerRays

/-! Association passes to complements of both events, including at atoms. -/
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

lemma positive_compl [IsProbabilityMeasure ν] {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (h : ν A * ν B ≤ ν (A ∩ B)) :
    ν Aᶜ * ν Bᶜ ≤ ν (Aᶜ ∩ Bᶜ) := by
  have hh : ν.real A * ν.real B ≤ ν.real (A ∩ B) := by
    simpa only [measureReal_def,ENNReal.toReal_mul] using
      ENNReal.toReal_mono (measure_ne_top ν (A ∩ B)) h
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,← measureReal_def,← measureReal_def,← measureReal_def,
    ← compl_union,probReal_compl_eq_one_sub (ha.union hb),probReal_compl_eq_one_sub ha,
    probReal_compl_eq_one_sub hb]
  linarith [measureReal_union_add_inter (μ := ν) (s := A) hb]

theorem Lower.upper [IsProbabilityMeasure ν] (h : Lower ν X Y)
    (hx : Measurable X) (hy : Measurable Y) (hs : IsUpperSet S) (ht : IsUpperSet T) :
    ν (X ⁻¹' S) * ν (Y ⁻¹' T) ≤ ν ((X ⁻¹' S) ∩ (Y ⁻¹' T)) := by
  have hu := positive_compl (hx hs.compl.ordConnected.measurableSet)
    (hy ht.compl.ordConnected.measurableSet) (h.lower hs.compl ht.compl)
  simpa only [preimage_compl,compl_compl] using hu

end Subthree.Frob.Loeb
