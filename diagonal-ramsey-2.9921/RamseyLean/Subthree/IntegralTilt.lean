import Subthree.IntegralValue

/-! Integrate the affine product entropy test over any auxiliary probability measure. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {γ : Measure Ω}
  {ρ : Measure Ξ} {f g : Ω → ℝ} {a b : ℝ}

variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ}

structure Cost (γ : Measure Ω) (f : Ω → ℝ) (a b : ℝ) : Prop where
  mass : HasMean γ f a
  entropy : HasMean γ (fun w => xlog (f w)) b

lemma Cost.via {T : Ω → Ξ} {h : Ξ → ℝ} (ht : Measurable T) (he : γ.map T = ρ)
    (hu : Cost ρ h a b) : Cost γ (fun w => h (T w)) a b :=
  ⟨HasMean.via ht he hu.mass, HasMean.via (T := T) (h := fun z => xlog (h z)) ht he hu.entropy⟩

lemma Cost.indicator [IsProbabilityMeasure γ] (h : Cost γ f a b) {k : ℝ}
    (hk : k = 0 ∨ k = 1) : Cost γ (fun w => k * f w) (k*a) (k*b) := by
  rcases hk with rfl|rfl
  · simp only [zero_mul]
    exact ⟨HasMean.const _ _,by simp only [xlog_zero]; exact HasMean.const _ _⟩
  simpa using h

theorem ProductBound.integral [IsProbabilityMeasure γ] (h : ProductBound μ ν L b)
    {F : W → Ω → ℝ} {G : V → Ω → ℝ} {A B : W → V → ℝ}
    (hf : ∀ i w, 0 ≤ F i w) (hg : ∀ y w, 0 ≤ G y w)
    (hc : ∀ i y, Cost γ (fun w => F i w * G y w) (A i y) (B i y)) :
    μ.mean (fun i => ν.mean (fun y => L i y * A i y)) ≤
      b * (1 + μ.mean (fun i => ν.mean (B i))) := by
  have hl := HasMean.mean μ fun i => HasMean.mean ν fun y => (hc i y).mass.scale (L i y)
  have hr := HasMean.mean μ fun i => HasMean.mean ν fun y => (hc i y).entropy
  apply hl.mono (((HasMean.const γ 1).add hr).scale b)
  intro w
  simpa only [zero_mul,sub_zero,exp_zero] using
    h.line (f := fun i => F i w) (g := fun y => G y w)
      (fun i => hf i w) (fun y => hg y w) 0

end Subthree.Ent
