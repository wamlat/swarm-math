import Subthree.LoebSweepEnds

/-! First moments and linear projections of the Gaussian family on independent copies. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}

lemma Normal.mean (h : Normal ν X) (hm : Measurable X) : (∫ ω, X ω ∂ν) = 0 := by
  have he := integral_map (μ := ν) hm.aemeasurable (f := fun z : ℝ => z)
    (by fun_prop)
  rw [h,integral_id_gaussianReal] at he
  exact he.symm

lemma Family.coordinate (h : Family ν H) (i : J) : Normal ν (H i) := by
  have he : linear (fun _ : Unit => 1) (fun _ => i) H = H i := by funext ω; simp [linear]
  rw [← he]
  exact h.projection _ _

lemma Family.mean (h : Family ν H) (i : J) : (∫ ω, H i ω ∂ν) = 0 :=
  (h.coordinate i).mean (h.meas i)

variable [IsProbabilityMeasure ν]

lemma fst_map (ν : Measure Ω) [IsProbabilityMeasure ν] (hm : Measurable X) :
    (ν.prod ν).map (fun ω => X ω.1) = ν.map X := by
  rw [← Function.comp_def,← Measure.map_map hm measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

lemma snd_map (ν : Measure Ω) [IsProbabilityMeasure ν] (hm : Measurable X) :
    (ν.prod ν).map (fun ω => X ω.2) = ν.map X := by
  rw [← Function.comp_def,← Measure.map_map hm measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul]

end Subthree.Frob.Loeb
