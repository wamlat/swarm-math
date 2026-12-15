import Subthree.PivotTilt

/-! Squaring the two-pivot remainder gives an exact third moment of the dual Gram kernel. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

lemma mean_sq_pair (ν : Weights V) (f : V → ℝ) :
    ν.mean f ^ 2 = ν.mean (fun y => ν.mean fun z => f y * f z) := by
  simp only [Weights.mean_scale,Weights.mean_right,pow_two]

theorem two_exact (μ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (hr : 0 < r) (t : ℝ) (w : V → ℝ) :
    μ.mean (fun v => μ.mean fun j =>
      energy μ (action ν L (fun y => w y * bump L r t v y * bump L r t j y))) =
      t^4 / r * ν.avg (fun y z => w y * w z * (gram μ (flip L) r y z)^3) := by
  let P := fun y z i => L i y * L i z
  have he (v j i : W) (y z : V) :
      L i y * (w y * bump L r t v y * bump L r t j y) *
      (L i z * (w z * bump L r t v z * bump L r t j z)) =
      ((t/r)^4 * (w y * w z)) * (P y z v * (P y z j * P y z i)) := by
    unfold P bump
    ring
  simp only [energy,action,mean_sq_pair,μ.mean_comm ν,he,Weights.avg_rows]
  rw [← Weights.mean_scale]
  apply congrArg ν.mean
  funext y
  rw [← Weights.mean_scale]
  apply congrArg ν.mean
  funext z
  simp only [Weights.mean_scale,Weights.mean_right,gram_eq,flip,P]
  field_simp

end Pivot
end Subthree.Weighted

