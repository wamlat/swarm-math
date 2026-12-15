import Subthree.RunCoveredTuples

/-! Changing a column law by the normalized product preserves absolute continuity and gives the exact penalty increment. -/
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
def updated : Weights V :=
  ν.change (fun y => f y / ν.mean f) (fun y => div_nonneg (hf y) hz.le) (by
    simp only [div_eq_mul_inv,Weights.mean_right,mul_inv_cancel₀ hz.ne'])

lemma updated_mass (y : V) :
    (updated hf hz).mass y = ν.mass y * (f y / ν.mean f) := rfl

lemma updated_null (y : V) (hy : ν.mass y = 0) : (updated hf hz).mass y = 0 := by
  rw [updated_mass,hy,zero_mul]

lemma updated_vanish (y : V) (hy : f y = 0) : (updated hf hz).mass y = 0 := by
  rw [updated_mass,hy,zero_div,mul_zero]

lemma updated_carried {Y : Finset V} (hy : ν.carried Y) :
    (updated hf hz).carried Y := fun y h => updated_null hf hz y (hy y h)

lemma updated_cost (r ξ : ℝ) :
    (updated hf hz).penaltyLog r ξ - ν.penaltyLog r ξ = logCost ν r ξ f := by
  rw [Weights.penaltyLog,Weights.penaltyLog,← mul_sub,
    ← Real.log_div (Weights.powerSum_pos _ _).ne' (Weights.powerSum_pos _ _).ne']
  unfold updated
  rw [Weights.escort_ratio]
  rfl

lemma updated_mean (g : V → ℝ) :
    (updated hf hz).mean g = ν.mean (fun y => g y * f y) / ν.mean f := by
  rw [Weights.mean,Weights.mean,sum_div]
  apply sum_congr rfl
  intro y _
  rw [updated_mass]
  ring

end Pivot

end Residual

end Subthree.Frob
