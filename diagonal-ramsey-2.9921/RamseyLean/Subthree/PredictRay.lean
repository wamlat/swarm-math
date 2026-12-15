import Subthree.SupportedNear

/-! Domination by a positive response controls the conditional mean of each rank-one factor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

lemma average_dominated (μ : Weights W) (hx : ∀ i, (T i - dyad (x i)).PosSemidef) :
    ‖average μ x‖^2 ≤ ‖average μ T‖ := by
  let p := average μ x
  change ‖p‖^2 ≤ _
  by_cases hp : p = 0
  · simp [hp]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hp))
  rw [← dyad_norm p]
  apply le_trans _ (Frob.inner_le (dyad p) (average μ T))
  rw [dyad_norm,← real_inner_self_eq_norm_sq,← pow_two]
  have he : ⟪p,p⟫ = μ.mean (fun i => ⟪p,x i⟫) := test_average μ x p
  rw [he,test_average]
  refine (Mixed.sq_mean _ _).trans (μ.mean_mono fun i => ?_)
  have h := positive_pair (dyad_pos p) (hx i)
  rw [inner_sub_right,dyad,dyad,dyad_inner] at h
  rw [pow_two]
  exact sub_nonneg.mp h

variable [DecidableEq W]

lemma predicted_ray (μ : Weights W) (z : W → W)
    (hx : ∀ i, (T i - dyad (x i)).PosSemidef) :
    energy μ x z ≤ μ.mean (fun i => ‖guess μ z T i‖) :=
  μ.mean_mono fun i => average_dominated (law μ z i) hx


end Partition

end Quad
end Subthree.Frob
