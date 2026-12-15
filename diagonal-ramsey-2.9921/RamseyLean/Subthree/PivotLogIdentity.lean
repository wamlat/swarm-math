import Subthree.PivotEscort

/-! Taylor error under the escort law and the exact normalization of the logarithm. -/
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

open Observe
variable {m k : ℕ}

open Ent Tails
variable {ξ u₀ : ℝ}

lemma mean_abs (ν : Weights V) (f : V → ℝ) :
    |ν.mean f| ≤ ν.mean (fun y => |f y|) := by
  apply (abs_sum_le_sum_abs _ _).trans_eq
  simp only [Weights.mean,abs_mul,abs_of_nonneg (ν.nonneg _)]

lemma powered_bound (ν : Weights V) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hp : 0 ≤ ξ) (hu : ξ ≤ 1) :
    |powered ν ξ f - (ν.escort (1+ξ)).mean f - ξ*rowCost (ν.escort (1+ξ)) f| ≤
      24*ξ^2*(1 + (ν.escort (1+ξ)).mean (fun y => (f y)^4)) := by
  let ζ := ν.escort (1+ξ)
  have he := ζ.mean_mono fun y => power_remainder (hf y) hp hu
  have ht := (mean_abs _ _).trans he
  simp only [Weights.mean_sub,Weights.mean_add,Weights.mean_scale,Weights.mean_const] at ht
  exact ht

lemma logCost_identity (ν : Weights V) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hz : 0 < ν.mean f) (hq : 0 < powered ν ξ f) (he : r*ξ = u) :
    logCost ν r ξ f = r*log (powered ν ξ f / ν.mean f) - u*log (ν.mean f) := by
  have hh : powered ν ξ (fun y => f y / ν.mean f) =
      powered ν ξ f / (ν.mean f)^(1+ξ) := by
    unfold powered
    simp_rw [Real.div_rpow (hf _) hz.le]
    simp only [Weights.mean,Finset.sum_div,mul_div_assoc]
  rw [logCost,hh,Real.log_div hq.ne' (Real.rpow_pos_of_pos hz _).ne',Real.log_rpow hz,
    Real.log_div hq.ne' hz.ne',← he]
  ring


end Pivot

end Residual

end Subthree.Frob
