import Subthree.TaylorExcess

/-! One pointwise estimate pays for the linearization error and both marginal losses. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b s : ℝ}
  {h : W → ℝ} {k : V → ℝ}

variable {w : W → V → ℝ} {a c d : ℝ}

open Subthree.Poisson
variable {x z p q ε : ℝ}

lemma taylor_error (hc : 0 < c) (he : 0 ≤ ε) (hb : ε ≤ c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z = x+p-q) :
    |exp (ε*z)-1-ε*x| ≤ ε*(p+q)+(ε/c)^2*(exp (c*z)+exp (c*|x|)) := by
  have hu := phi_either hc he hb x z
  unfold φ at hu
  have hn := mul_nonneg (sq_nonneg (ε/c)) (add_nonneg (exp_pos (c*z)).le (exp_pos (c*|x|)).le)
  apply abs_le.mpr
  constructor
  · have hl : x-(p+q) ≤ z := by linarith only [hp,hz]
    linarith only [hn,mul_le_mul_of_nonneg_left hl he,Real.add_one_le_exp (ε*z)]
  have hl : max x z ≤ x+(p+q) := max_le (by linarith only [hp,hq]) (by linarith only [hq,hz])
  have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right x z) he)
  linarith only [ht,hu,mul_le_mul_of_nonneg_left hl he]

lemma taylor_charge (hc : 0 < c) (he : 0 ≤ ε) (hb : 2*ε ≤ c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z = x+p-q) :
    |exp (ε*z)-1-ε*x| + 2*upperLoss (exp (ε*z)) ≤
      ε*(p+q)+(ε/c)^2*(9*exp (c*z)+exp (c*|x|)) := by
  linarith only [taylor_error hc he (by linarith only [hb,he] : ε ≤ c) hp hq hz,
    loss_scaled hc he hb z]

end Normal
end Subthree.Ent
