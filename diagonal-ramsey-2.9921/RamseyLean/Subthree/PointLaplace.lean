import Subthree.PointIndependent

/-! Joint exponential moments of all finite linear combinations, with arbitrary real coefficients. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}

theorem factorials.laplace (h : factorials μ M) (t : J → ℝ) :
    Integrable (fun ω => exp (∑ j, t j * M j ω)) μ ∧
    (∫ ω, exp (∑ j, t j * M j ω) ∂μ) =
      exp (∑ j, (exp (t j)-1) * meanCount μ M j) := by
  have he := h.tests (g := fun j k => exp (t j * k))
    (b := fun j => exp ((exp (t j)-1) * meanCount μ M j))
    (fun _ _ => (exp_pos _).le) (fun j _ _ hW hw => hW.exponential hw (t j))
  simpa only [Real.exp_sum] using he

theorem FactorialLaw.laplace (h : FactorialLaw μ N) (S : Finset A) (t : A → ℝ) :
    Integrable (fun ω => exp (∑ a ∈ S, t a * N a ω)) μ ∧
      (∫ ω, exp (∑ a ∈ S, t a * N a ω) ∂μ) =
        exp (∑ a ∈ S, (exp (t a)-1) * ∫ ω, (N a ω:ℝ) ∂μ) := by
  simpa only [meanCount,← sum_attach (s := S)] using!
    (h.mixed S).laplace (fun a => t a.val)

end Subthree.Poisson
