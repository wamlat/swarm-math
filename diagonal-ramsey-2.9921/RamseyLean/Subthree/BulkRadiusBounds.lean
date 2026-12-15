import Subthree.BulkRadius

/-! The radius is uniformly small and its mean gains two further powers of the error parameter. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

omit [Fintype V] in
lemma weighted_radius (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (hq : ∀ y, ‖q y‖ ≤ C)
    (he : e ≤ 1) (he' : 0 < e) (y : V) :
    g y * radius e q y ∈ Set.Icc (0:ℝ) (e^2*(C^2+1)) := by
  have hp := (radius_pos he' q y).le
  refine ⟨mul_nonneg (hg y).1 hp,(mul_le_of_le_one_left hp (hg y).2).trans ?_⟩
  unfold radius
  exact mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hq y) _) (pow_le_one₀ he'.le he))
    (sq_nonneg _)

lemma mean_radius (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    (he : 0 < e) (hq : ν.mean (fun y => ‖q y‖^2) ≤ K*e^2) :
    ν.mean (fun y => g y * radius e q y) ≤ (K+1)*e^4 := by
  apply (ν.mean_mono fun y => mul_le_of_le_one_left (radius_pos he q y).le (hg y).2).trans
  unfold radius
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hq _) (sq_nonneg e)).trans_eq (by ring)

def penalty (p δ c h a C K e : ℝ) :=
  2 * cost p δ c (log a⁻¹+h) (e^2*(C^2+1)) ((K+1)*e^4) (e⁻¹*C)


end Bulk

end Subthree
