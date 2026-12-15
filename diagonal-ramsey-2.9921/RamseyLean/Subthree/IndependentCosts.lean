import Subthree.QuadraticCost

/-! Control both independent tests with the same choice of the spectral cap. -/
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

def jointCost (K₁ M B : ℝ) :=
  ((K₁^2)^2 * √M) * √B + ((K₁^2*K₁^2)^2 * √M) * √B

lemma SplitBounds.both_costs (h : SplitBounds A n D K₁) (hx : gramMoment μ x 4 ≤ M)
    (hy : gramMoment μ y 4 ≤ B) (hw : gramMoment μ w 4 ≤ B)
    {R : W → Matrix J J ℝ} (hr : ∀ i, Capped (R i) (output A (x i)) τ) :
    μ.mean (fun i => cost μ y (R i) + cost μ w (pull A (R i))) ≤ jointCost K₁ M B := by
  have hk := h.pos
  rw [Weights.mean_add]
  apply add_le_add
  · refine le_trans ?_ (cost_mean h.lift_op (by positivity) hx hy fun i => output_vec A (x i))
    exact μ.mean_mono fun i => cost_mono _ _ (hr i).pos (hr i).below
  · have ho : Op ((liftFamily A)ᵀ * liftFamily A) (K₁^2*K₁^2) :=
      Op.trans (Op.transpose h.lift_op (sq_nonneg _)) (sq_nonneg _) h.lift_op
    have he (i : W) : vectorize (pull A (output A (x i))) =
        ((liftFamily A)ᵀ * liftFamily A) * prodVec (x i) (x i) := by
      rw [pull_vec,output_vec,Matrix.mul_assoc]
    refine le_trans ?_ (cost_mean ho (by positivity) hx hw he)
    exact μ.mean_mono fun i => cost_mono _ _
      (transfer_positive _ (hr i).pos) (transfer_mono _ (hr i).below)


end Localize

end Residual

end Subthree.Frob
