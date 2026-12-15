import Subthree.ShearAction

/-! Combine independent product tests, tracking their mass and their entropy relative to the mass. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {γ : Measure Ω}
  {ρ : Measure Ξ} {f g : Ω → ℝ} {a b : ℝ}

variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ}

variable {g' : Ξ → ℝ} {c d : ℝ}

lemma HasMean.prod [SFinite γ] [SFinite ρ] (h : HasMean γ f a) (k : HasMean ρ g' b) :
    HasMean (γ.prod ρ) (fun z => f z.1 * g' z.2) (a*b) :=
  ⟨h.finite.mul_prod k.finite,by rw [integral_prod_mul,h.value,k.value]⟩

def Charged (γ : Measure Ω) (f : Ω → ℝ) (a b : ℝ) :=
  Cost γ f a (xlog a + a*b)

lemma Charged.prod [SFinite γ] [SFinite ρ] (h : Charged γ f a b) (k : Charged ρ g' c d) :
    Charged (γ.prod ρ) (fun z => f z.1 * g' z.2) (a*c) (b+d) := by
  unfold Charged at *
  refine ⟨h.mass.prod k.mass,?_⟩
  apply ((h.entropy.prod k.mass).add (h.mass.prod k.entropy)).congr
  · exact fun z => (xlog_mul _ _).symm
  rw [xlog_mul]
  ring

lemma Charged.scale (h : Charged γ f a b) (k : ℝ) :
    Charged γ (fun z => k * f z) (k*a) b := by
  unfold Charged at *
  refine ⟨h.mass.scale k,?_⟩
  apply ((h.mass.scale (xlog k)).add (h.entropy.scale k)).congr
  · exact fun z => (xlog_mul _ _).symm
  rw [xlog_mul]
  ring

lemma charged_exp (h : Cost γ f (exp a) (exp a*(a+b))) : Charged γ f (exp a) b := by
  unfold Charged xlog
  rwa [Real.log_exp,← mul_add]

end Subthree.Ent
