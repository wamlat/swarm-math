import Subthree.GraphTestRate

/-! Compare the graph payoff with the first variation and allow a trace approximation to the linear term. -/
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

lemma entry_comparison {l w z k : ℝ} (h : |l| ≤ k) :
    l*z ≤ l*w - l + k*|w-1-z| := by
  have he := mul_le_mul_of_nonneg_right h (abs_nonneg (w-1-z))
  rw [← abs_mul] at he
  linarith only [(neg_le_abs _).trans he]

lemma compare_weight {w H : W → V → ℝ} {b : ℝ}
    (ht : ∀ i y, |T i y| ≤ b) (hc : ∀ i, ν.mean (T i) = 0) (μ : Weights W)
    (ε τ : ℝ) :
    ε*(2*τ)*μ.mean (fun i => ν.mean fun j => T i j * H i j) ≤
      μ.mean (fun i => ν.mean fun j => T i j*w i j) +
      b*μ.mean (fun i => ν.mean fun j => |w i j-1-ε*(2*τ*H i j)|) := by
  have he (i : W) (j : V) : ε*(2*τ)*(T i j * H i j) ≤
      T i j*w i j-T i j + b*|w i j-1-ε*(2*τ*H i j)| := by
    rw [show ε*(2*τ)*(T i j * H i j) = T i j*(ε*(2*τ*H i j)) by ring]
    exact entry_comparison (ht i j)
  have hu := μ.mean_mono fun i => ν.mean_mono (he i)
  simpa only [Weights.mean_add,Weights.mean_sub,Weights.mean_scale,hc,sub_zero] using hu

lemma trace_payoff {Y Z : W → V → ℝ} (hb : 0 ≤ b) (ho : Weighted.Op μ ν T b) :
    μ.mean (fun i => ν.mean fun j => T i j*Z i j) ≤
      μ.mean (fun i => ν.mean fun j => T i j*Y i j) +
      √b * nuclear (encode μ ν Y - encode μ ν Z) := by
  rw [← encode_inner,← encode_inner]
  have he := (nuclear_dual (encode μ ν Y - encode μ ν Z)).2 _ (Real.sqrt_nonneg _) _
    (encode_op ho hb)
  rw [real_inner_comm,inner_sub_right] at he
  linarith only [(neg_le_abs _).trans he]

end Residual

end Subthree.Frob
