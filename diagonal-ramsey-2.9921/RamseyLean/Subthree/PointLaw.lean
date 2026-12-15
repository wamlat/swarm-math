import Subthree.PointLaplace

/-! Independent Poisson counts at their individual rates, allowing zero intensities. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}
open ProbabilityTheory

structure IndependentCounts (μ : Measure Ω) (N : A → Ω → ℕ) : Prop where
  meas : ∀ a, Measurable (N a)
  first : ∀ a, Integrable (fun ω => (N a ω:ℝ)) μ
  indep : iIndepFun N μ
  mass : ∀ a r, (μ.map (N a)) {r} =
    ENNReal.ofReal (exp (-(∫ ω, (N a ω:ℝ) ∂μ)) *
      ((∫ ω, (N a ω:ℝ) ∂μ)^r / (r.factorial:ℝ)))

theorem FactorialLaw.poisson [IsProbabilityMeasure μ] (h : FactorialLaw μ N) :
    IndependentCounts μ N := ⟨h.meas,h.first,h.independent,h.point⟩

end Subthree.Poisson
