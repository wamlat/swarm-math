import Subthree.RunDeletionLargePrice

/-! Row multipliers can be moved to the adjoint before estimating the negative term. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Weighted
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {n r u δ c : ℝ}

open Ent
variable {σ ρ : Weights W} {a b l : ℝ} {T : Finset V}

lemma weighted_factor [DecidableEq V] (ν : Weights V) (L : W → V → ℝ) (T : Finset V)
    (r : ℝ) (σ ρ : Weights W) (f : W → ℝ) :
    σ.mean (fun i => ρ.mean (Weighted.masked ν L r T i) * f i) =
      ν.mean (fun y => (if y ∈ T then 1 else 0) * (adjoint σ L f y * D ρ L y)) / r := by
  let m := fun y => if y ∈ T then (1:ℝ) else 0
  let A := fun i y => L i y * f i
  have he (i v : W) : Weighted.masked ν L r T i v * f i =
      Ent.masked ν A L m i v * r⁻¹ := by
    rw [masked_mean,div_eq_mul_inv,mul_right_comm,← Weights.mean_right]
    congr 1
    unfold Ent.masked
    congr 1
    funext y
    by_cases hy : y ∈ T <;> simp [A,m,hy]
    ring
  have hx (i : W) : ρ.mean (Weighted.masked ν L r T i) * f i =
      ρ.mean (Ent.masked ν A L m i) * r⁻¹ := by
    rw [← Weights.mean_right,← Weights.mean_right]
    exact congrArg ρ.mean (funext (he i))
  simp_rw [hx]
  rw [Weights.mean_right,Ent.factor,div_eq_mul_inv]
  rfl


end Weighted

end Subthree
