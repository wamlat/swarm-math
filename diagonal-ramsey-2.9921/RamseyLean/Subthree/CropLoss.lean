import Subthree.CropObservation

/-! Control the lost second Gram moment by average length and a fourth moment. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

open Padded (slot)
variable {k l : ℕ}

omit [Fintype W] in
lemma crop_loss_point (x : W → Vec I) (n : ℝ) (hb : 0 ≤ B) (i j : W) :
    B*(n*kernel x i j^2) ≤ B*(n*kernel (crop x B) i j^2) + n^2*kernel x i j^4 +
      (‖x i‖^2+‖x j‖^2) := by
  rcases (crop_drop x B).kernel_cases i j with he|⟨he,h⟩
  · rw [he]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hl : B^2 ≤ ‖x i‖^2+‖x j‖^2 := by
    rcases h with h|h <;>
      linarith only [pow_le_pow_left₀ hb h 2,sq_nonneg ‖x i‖,sq_nonneg ‖x j‖]
  rw [he]
  linarith only [hl,sq_nonneg (B - n*kernel x i j^2),sq_nonneg (B + n*kernel x i j^2)]

lemma crop_loss (μ : Weights W) (x : W → Vec I) (n : ℝ) (hb : 0 ≤ B) :
    B*(n*gramMoment μ x 2) ≤ B*(n*gramMoment μ (crop x B) 2) +
      n^2*gramMoment μ x 4 + 2*μ.mean (fun i => ‖x i‖^2) := by
  have hu := μ.avg_mono (crop_loss_point x n hb)
  have hi : μ.avg (fun i _ => ‖x i‖^2) = μ.mean (fun i => ‖x i‖^2) := by
    simp only [Weights.avg_rows,Weights.mean_const]
  have hj : μ.avg (fun _ j => ‖x j‖^2) = μ.mean (fun i => ‖x i‖^2) := by
    simp only [Weights.avg_columns,Weights.mean_const]
  simpa only [gramMoment,Weights.avg_scale,Weights.avg_add,hi,hj,two_mul] using hu


end Localize

end Residual

end Subthree.Frob
