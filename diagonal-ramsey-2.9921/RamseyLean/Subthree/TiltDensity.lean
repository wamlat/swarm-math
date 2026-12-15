import Subthree.IntegralTilt

/-! Compute a mass and an entropy integral by evaluating the log density under the shifted law. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {γ : Measure Ω}
  {ρ : Measure Ξ} {f g : Ω → ℝ} {a b : ℝ}

lemma HasMean.density {T : Ω → Ω} (ht : Measurable T)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (he : γ.map T = γ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hg : Measurable g) (h : HasMean γ (fun x => g (T x)) a) :
    HasMean γ (fun x => f x * g x) a := by
  have hu : Integrable g (γ.map T) :=
    (integrable_map_measure hg.aestronglyMeasurable ht.aemeasurable).mpr h.finite
  have hv := (integral_map ht.aemeasurable hu.aestronglyMeasurable).trans h.value
  have hm : ∀ᵐ x ∂γ, ENNReal.ofReal (f x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [he,integrable_withDensity_iff hf.ennreal_ofReal hm] at hu
  rw [he,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal hm] at hv
  constructor
  · simpa only [ENNReal.toReal_ofReal (hp _),mul_comm] using hu
  simpa only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] using hv

lemma Cost.from_density [IsProbabilityMeasure γ] {T : Ω → Ω} (ht : Measurable T)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (he : γ.map T = γ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hg : Measurable g) (hm : ∀ x, g x = a * f x)
    (h : HasMean γ (fun x => log (g (T x))) b) : Cost γ g a (a*b) := by
  have hu := HasMean.density ht hf hp he (g := fun _ => 1) measurable_const (HasMean.const γ 1)
  have hv := HasMean.density ht hf hp he (g := fun x => log (g x)) hg.log h
  constructor
  · exact (hu.scale a).congr (fun x => by rw [hm x,mul_one]) (mul_one _)
  apply (hv.scale a).congr _ rfl
  intro x
  rw [xlog,← mul_assoc,← hm x]

end Subthree.Ent
