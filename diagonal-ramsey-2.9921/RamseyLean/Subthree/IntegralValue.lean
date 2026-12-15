import Subthree.RunKernelSpan

/-! Carry integrability and the value of the integral together through finite mixtures and changes of variables. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {γ : Measure Ω}
  {ρ : Measure Ξ} {f g : Ω → ℝ} {a b : ℝ}

variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ}

structure HasMean (γ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  finite : Integrable f γ
  value : (∫ w, f w ∂γ) = a

namespace HasMean

lemma congr (h : HasMean γ f a) (hf : ∀ w, f w = g w) (ha : a = b) : HasMean γ g b :=
  funext hf ▸ ha ▸ h

lemma add (h : HasMean γ f a) (k : HasMean γ g b) :
    HasMean γ (fun w => f w + g w) (a+b) :=
  ⟨h.finite.add k.finite,by rw [integral_add h.finite k.finite,h.value,k.value]⟩

lemma scale (h : HasMean γ f a) (c : ℝ) : HasMean γ (fun w => c*f w) (c*a) :=
  ⟨h.finite.const_mul _,by rw [integral_const_mul,h.value]⟩

lemma const (γ : Measure Ω) [IsProbabilityMeasure γ] (c : ℝ) : HasMean γ (fun _ => c) c :=
  ⟨integrable_const _,by simp⟩

lemma total {F : I → Ω → ℝ} {A : I → ℝ} (h : ∀ i, HasMean γ (F i) (A i)) :
    HasMean γ (fun w => ∑ i, F i w) (∑ i, A i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).finite),by
    rw [integral_finsetSum _ (fun i _ => (h i).finite)]
    exact sum_congr rfl fun i _ => (h i).value⟩

lemma mean (μ : Weights W) {F : W → Ω → ℝ} {A : W → ℝ} (h : ∀ i, HasMean γ (F i) (A i)) :
    HasMean γ (fun w => μ.mean fun i => F i w) (μ.mean A) :=
  total (fun i => (h i).scale (μ.mass i))

lemma mono (h : HasMean γ f a) (k : HasMean γ g b) (he : ∀ w, f w ≤ g w) : a ≤ b := by
  rw [← h.value,← k.value]
  exact integral_mono h.finite k.finite he

lemma via {T : Ω → Ξ} {h : Ξ → ℝ} (ht : Measurable T) (he : γ.map T = ρ)
    (hu : HasMean ρ h a) : HasMean γ (fun w => h (T w)) a := by
  subst ρ
  exact ⟨hu.finite.comp_measurable ht,
    (integral_map ht.aemeasurable hu.finite.aestronglyMeasurable).symm.trans hu.value⟩

end HasMean

end Subthree.Ent
