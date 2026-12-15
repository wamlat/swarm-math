import Subthree.LoebLayer

/-! Layer integration in a single variable converts comparisons for upper events into weighted test comparisons. -/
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

def upperLevel (f : ℝ → ℝ≥0∞) (t : ℝ) := {x | 0 < t ∧ ENNReal.ofReal t < f x}

lemma upper_level (hf : Monotone f) (t : ℝ) : IsUpperSet (upperLevel f t) :=
  fun _ _ hxy hx => ⟨hx.1,hx.2.trans_le (hf hxy)⟩

omit [MeasurableSpace Ω] in
lemma layer_set (X : Ω → ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    (fun ω => layer (f (X ω)) t) = (X ⁻¹' upperLevel f t).indicator 1 := by
  funext ω
  simp only [layer,upperLevel,Set.indicator,Set.mem_preimage,Set.mem_ofPred_eq,Pi.one_apply]

theorem test_upper [IsFiniteMeasure ν] {H : Ω → ℝ≥0∞}
    (hh : Measurable H) (hx : Measurable X) (hf : Measurable f) (hf' : Monotone f)
    (h : ∀ S : Set ℝ, IsUpperSet S →
      (∫⁻ ω, H ω ∂ν) * ν (X ⁻¹' S) ≤ ∫⁻ ω, H ω * (X ⁻¹' S).indicator 1 ω ∂ν) :
    (∫⁻ ω, H ω ∂ν) * (∫⁻ ω, f (X ω) ∂ν) ≤ ∫⁻ ω, H ω * f (X ω) ∂ν := by
  have he := layer_weight (ν := ν) (H := fun _ => 1)
    (J := fun ω => f (X ω)) measurable_const (hf.comp hx)
  simp only [one_mul] at he
  have hm : Measurable (fun w : Ω × ℝ => layer (f (X w.1)) w.2) :=
    layer_meas.comp (((hf.comp hx).comp measurable_fst).prodMk measurable_snd)
  rw [layer_weight hh (show Measurable fun ω => f (X ω) from hf.comp hx),he,
    ← lintegral_const_mul _ hm.lintegral_prod_left']
  refine lintegral_mono fun t => ?_
  simp only [show ∀ ω, layer (f (X ω)) t = (X ⁻¹' upperLevel f t).indicator 1 ω from
    congrFun (layer_set X f t),lintegral_indicator_one (hx (upper_level hf' t).ordConnected.measurableSet)]
  exact h _ (upper_level hf' t)

end Subthree.Frob.Loeb
