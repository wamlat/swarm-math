import Subthree.PointSingle

/-! The finite joint law agrees with the product of its marginals on all singletons. This gives independence of the entire family. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}
open ProbabilityTheory

theorem factorials.independent [IsProbabilityMeasure μ] (h : factorials μ M)
    (hm : ∀ j, Measurable (M j)) : iIndepFun M μ := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)]
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.pi_singleton,h.vector hm v]
  exact prod_congr rfl fun j _ => (h.point hm j (v j)).symm

theorem FactorialLaw.independent [IsProbabilityMeasure μ] (h : FactorialLaw μ N) :
    iIndepFun N μ := by
  rw [iIndepFun_iff_finset]
  exact fun S => (h.mixed S).independent fun _ => h.meas _

theorem FactorialLaw.point [IsFiniteMeasure μ] (h : FactorialLaw μ N) (a : A) (r : ℕ) :
    (μ.map (N a)) {r} = ENNReal.ofReal (pointWeight (∫ ω, (N a ω:ℝ) ∂μ) r) :=
  (h.mixed {a}).point (fun _ => h.meas _) ⟨a,mem_singleton_self _⟩ r

end Subthree.Poisson
