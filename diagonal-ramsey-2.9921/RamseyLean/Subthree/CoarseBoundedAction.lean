import Subthree.CoarseTail

/-! A bounded input has an output moment controlled by the exponential column test. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

def out (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (p : ℕ) (f : V → ℝ) :=
  μ.mean fun w => (action ν L f w)^p

def boundedCost (a H : ℝ) (q : ℕ) := 2^q * Weighted.momentBound a H q

lemma bounded_output (ht : Weighted.Tests μ ν L a H) (ha : 0 < a)
    (f : V → ℝ) (q : ℕ) :
    μ.mean (fun w => |action ν L (fun v => small (f v)) w|^q) ≤ boundedCost a H q := by
  let g := fun v => small (f v)/2
  have hg (v : V) : |g v| ≤ 1 := by
    rw [show g v = _ from rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
    exact small_le _
  have he (w) : action ν L (fun v => small (f v)) w = 2 * action ν L g w := by
    rw [action,action,← Weights.mean_scale]
    congr 1
    funext v
    unfold g
    ring
  simp only [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow,Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (Weighted.moment_of_exp ha (ht g hg) q) (by positivity)

end Sections

end Subthree.Frob.Residual.Retain
