import Subthree.LoebUpperTails

/-! A layer representation that allows unbounded extended nonnegative tests. -/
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

def layer (a : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ ENNReal.ofReal t < a then 1 else 0

lemma layer_meas : Measurable (Function.uncurry layer) := by
  apply Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd.ennreal_ofReal measurable_fst))
    measurable_const measurable_const

lemma layer_integral (a : ℝ≥0∞) : (∫⁻ t, layer a t) = a := by
  by_cases ha : a = ⊤
  · subst a
    have he : layer ⊤ = (Ioi (0:ℝ)).indicator 1 := by
      funext t
      simp [layer,Set.indicator,ENNReal.ofReal_lt_top]
    rw [he,lintegral_indicator_one measurableSet_Ioi,Real.volume_Ioi]
  have he : layer a = (Ioo 0 a.toReal).indicator 1 := by
    funext t
    by_cases ht : 0 < t
    · simp [layer,Set.indicator,ht,ENNReal.ofReal_lt_iff_lt_toReal ht.le ha]
    · simp [layer,Set.indicator,ht]
  rw [he,lintegral_indicator_one measurableSet_Ioo,Real.volume_Ioo,sub_zero,
    ENNReal.ofReal_toReal ha]

lemma layer_weight [IsFiniteMeasure ν] {H J : Ω → ℝ≥0∞} (hh : Measurable H)
    (hj : Measurable J) :
    (∫⁻ ω, H ω * J ω ∂ν) = ∫⁻ t, ∫⁻ ω, H ω * layer (J ω) t ∂ν := by
  have hm : Measurable (fun w : Ω × ℝ => H w.1 * layer (J w.1) w.2) :=
    (hh.comp measurable_fst).mul
      (layer_meas.comp ((hj.comp measurable_fst).prodMk measurable_snd))
  rw [← lintegral_lintegral_swap (f := fun ω t => H ω * layer (J ω) t) hm.aemeasurable]
  apply lintegral_congr
  intro ω
  have hk : Measurable (layer (J ω)) :=
    layer_meas.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hk,layer_integral]

end Subthree.Frob.Loeb
