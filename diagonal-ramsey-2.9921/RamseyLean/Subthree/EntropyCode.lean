import Subthree.PartitionInfo

/-! Bound the entropy of a deterministic refinement by testing its joint law against positive masses on its support. -/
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

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {E : Type} [Fintype E]

lemma entropy_code (p : Weights E) (q : E → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hp : ∀ j, 0 < p.mass j → 0 < q j) :
    entropy p ≤ p.mean (fun j => -log (q j)) + ((∑ j, q j)-1) := by
  rw [entropy,Observe.cross,Weights.mean,Weights.mean,← p.total,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rcases (p.nonneg j).eq_or_lt with h|h
  · rw [← h]; simpa using hq j
  have hs := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (hp j h) h)) h.le
  rw [Real.log_div (hp j h).ne' h.ne',mul_sub (p.mass j) (q j/p.mass j),
    mul_div_cancel₀ _ h.ne'] at hs
  linarith only [hs]

variable [DecidableEq E]

lemma join_entropy (μ : Weights W) (z : W → W) (b : W → E) :
    info μ (Observe.join z b) = entropy (output μ fun i => (z i,b i)) := by
  rw [info,entropy,Observe.cross,output_mean]
  apply congrArg μ.mean
  funext i
  simp [output,weight,part,join_iff,Weights.mean,sum_filter]


end Partition

end Quad
end Subthree.Frob
