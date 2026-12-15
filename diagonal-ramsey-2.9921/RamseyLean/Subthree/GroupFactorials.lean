import Subthree.GroupOrders

/-! A law expressed by all mixed falling factorial moments on finite sets of coordinates. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}

def falling (M : J → Ω → ℕ) (m : J → ℕ) (ω : Ω) : ℝ :=
  ∏ j, ((M j ω).descFactorial (m j) : ℝ)

def factorials (μ : Measure Ω) (M : J → Ω → ℕ) :=
  ∀ m : J → ℕ, Integrable (falling M m) μ ∧
    (∫ ω, falling M m ω ∂μ) = ∏ j, (∫ ω, (M j ω:ℝ) ∂μ) ^ m j

structure FactorialLaw (μ : Measure Ω) (N : A → Ω → ℕ) : Prop where
  meas : ∀ a, Measurable (N a)
  first : ∀ a, Integrable (fun ω => (N a ω:ℝ)) μ
  mixed : ∀ S : Finset A, factorials μ (fun a : ↥S => N a.val)

end Subthree.Poisson
