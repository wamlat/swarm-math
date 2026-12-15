import Subthree.PivotTaylorCost

/-! The signed difference between the escort law and the original law is exactly the drift divided by the power. -/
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

variable {p : ℕ}

def score (ν : Weights V) (p : ℕ) (ξ : ℝ) := drift ν (ν.escort (1+ξ)) p

lemma ratio_escort (ν : Weights V) (hξ : 0 ≤ ξ) (i : V) :
    ν.mass i * ratio ν (ν.escort (1+ξ)) i = (ν.escort (1+ξ)).mass i := by
  rcases (ν.nonneg i).eq_or_lt with hi|hi
  · simp [Weights.escort,← hi,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]
  exact mul_div_cancel₀ _ hi.ne'

lemma score_integral (ν : Weights V) (p : ℕ) (hξ : 0 ≤ ξ) (f : V → ℝ) :
    ν.mean (fun i => score ν p ξ i * f i) =
      (p:ℝ)*((ν.escort (1+ξ)).mean f - ν.mean f) := by
  simp only [score,drift,Weights.mean,mul_sub,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := ratio_escort ν hξ i
  linear_combination (p:ℝ)*f i*h

lemma score_centered (ν : Weights V) (p : ℕ) (hξ : 0 ≤ ξ) : ν.mean (score ν p ξ) = 0 := by
  simpa only [mul_one,Weights.mean_const,sub_self,mul_zero] using
    score_integral ν p hξ (fun _ => 1)

def powered (ν : Weights V) (ξ : ℝ) (f : V → ℝ) :=
  (ν.escort (1+ξ)).mean fun y => f y ^ (1+ξ)

def logCost (ν : Weights V) (r ξ : ℝ) (f : V → ℝ) :=
  r * log (powered ν ξ (fun y => f y / ν.mean f))


end Pivot

end Residual

end Subthree.Frob
