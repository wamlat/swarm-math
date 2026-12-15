import Subthree.AffineMoments

/-! Independent shifts and rescalings in a finite set of coordinates, and their total entropy. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
variable {I : Type} [Fintype I] {b : I → ℝ} (s : I → ℝ)

def push (b s z : I → ℝ) (i : I) := aff (b i) (s i) (z i)

def likelihood (b s z : I → ℝ) := ∏ i, ratio (b i) (s i) (z i)

def rent (b s : I → ℝ) := ∑ i, (fee (b i) + ((b i)^2*s i)^2/2)

omit [Fintype I] in
lemma push_meas (b : I → ℝ) : Measurable (push b s) :=
  Measurable.of_eval fun i => (aff_meas _ _).comp (measurable_pi_apply i)

lemma like_meas (b : I → ℝ) : Measurable (likelihood b s) := by
  unfold likelihood ratio
  fun_prop

lemma like_pos (hb : ∀ i, 0 < b i) (z : I → ℝ) : 0 < likelihood b s z :=
  Finset.prod_pos fun i _ => ratio_pos (hb i) _ _

lemma push_law (hb : ∀ i, 0 < b i) :
    (stdLaw I).map (push b s) =
      (stdLaw I).withDensity (fun z => ENNReal.ofReal (likelihood b s z)) := by
  have hq (i : I) : IsProbabilityMeasure ((gaussianReal 0 1).map (aff (b i) (s i))) :=
    (Measure.isProbabilityMeasure_map_iff (aff_meas _ _).aemeasurable).mpr inferInstance
  have hu (i : I) : IsProbabilityMeasure ((gaussianReal 0 1).withDensity
      (fun z => ENNReal.ofReal (ratio (b i) (s i) z))) := by
    rw [← ratio_law (hb i)]
    exact hq i
  unfold push stdLaw
  rw [Measure.pi_map_pi (fun i => (aff_meas _ _).aemeasurable)]
  simp_rw [ratio_law (hb _)]
  exact product _ (fun i => ratio_meas (b i) (s i)) (fun i z => (ratio_pos (hb i) (s i) z).le) hu

lemma log_likelihood (hb : ∀ i, 0 < b i) :
    HasMean (stdLaw I) (fun z => log (likelihood b s (push b s z))) (rent b s) := by
  have h (i : I) := HasMean.via (T := Function.eval i)
    (measurable_pi_apply i) (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).map_eq
    (log_mean (hb i) (s i))
  apply (HasMean.total h).congr _ rfl
  intro z
  unfold likelihood
  rw [Real.log_prod (fun i _ => (ratio_pos (hb i) _ _).ne')]
  rfl

end Normal
end Subthree.Ent
