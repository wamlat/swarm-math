import Subthree.PivotChangeLaw

/-! At the original shift, the new row factor is exactly the old factor times the positive-part power. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Overlaps.Cert (Arm Seed Feature factor allowed)
variable {f : V → ℝ} {p : ℝ} {m : ℕ} (hf : ∀ y, 0 ≤ f y) (hz : 0 < ν.mean f)
variable (A : Arm V p r) (hf : ∀ y, 0 ≤ f y) (hm : 0 < A.ν.mean f)
  {i : V} (hi : 0 < A.Δ i) (hn : 0 < m)
include hi hn

lemma updated_excess :
    (updated hf hm).excess A.H p A.β i =
    A.Δ i * (1 + (Ent.action A.ν (Subthree.Matrix.L A m) f i / A.ν.mean f) / m) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hn
  have he : Ent.action A.ν (Subthree.Matrix.L A m) f i =
      (m / A.Δ i) * (A.ν.mean (fun y => A.H i y*f y) - A.ν.mean (A.H i) * A.ν.mean f) := by
    simp only [Ent.action,Subthree.Matrix.L,mul_assoc,sub_mul,Weights.mean_scale,Weights.mean_sub]
  rw [Weights.excess,updated_mean,he]
  field_simp
  unfold Arm.Δ Weights.excess
  ring

lemma updated_factor :
    factor p A.H m (updated hf hm) A.β i = factor p A.H m A.ν A.β i *
      bump m (Ent.action A.ν (Subthree.Matrix.L A m) f i / A.ν.mean f) := by
  rw [factor,factor,bump,← mul_pow,mul_assoc,
    max_eq_left (show 0 ≤ A.ν.excess A.H p A.β i from hi.le)]
  change (A.β * max _ 0)^m = (A.β * (A.Δ i * max _ 0))^m
  rw [mul_max_of_nonneg _ _ hi.le,mul_zero,updated_excess A hf hm hi hn]

end Pivot

end Residual

end Subthree.Frob
