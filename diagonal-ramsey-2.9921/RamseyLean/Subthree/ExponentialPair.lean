import Subthree.ReplacementTail

/-! Pair a column exponential estimate with a row exponential estimate without requiring independence of their arguments. -/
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

lemma exp_pair (hc : 0 ≤ c) (x y : ℝ) :
    exp (c*(x+y)) ≤ exp (2*c*|x|) + exp (2*c*y) := by
  rcases le_total y |x| with h|h
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hc,mul_le_mul_of_nonneg_left (le_abs_self x) hc]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ((le_abs_self x).trans h) hc]

lemma exponential_pair {Y Z : W → V → ℝ} (hc : 0 ≤ c)
    (hx : ∀ i, ν.mean (fun j => exp (2*c*|T i j|)) ≤ a)
    (hy : ∀ j, μ.mean (fun i => exp (2*c*Y i j)) ≤ b)
    (he : ∀ i j, Z i j = T i j + Y i j) :
    μ.mean (fun i => ν.mean (fun j => exp (c*Z i j))) ≤ a+b := by
  have hh (i : W) (j : V) : exp (c*Z i j) ≤ exp (2*c*|T i j|)+exp (2*c*Y i j) := by
    rw [he]; exact exp_pair hc _ _
  apply (μ.mean_mono fun i => ν.mean_mono (hh i)).trans
  simp only [Weights.mean_add]
  apply add_le_add (μ.mean_le hx)
  rw [Weights.mean_comm]
  exact ν.mean_le hy


end Residual

end Subthree.Frob
