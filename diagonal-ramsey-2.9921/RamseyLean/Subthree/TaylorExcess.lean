import Subthree.ScaledTaylor

/-! The positive marginal excess has a quadratic bound using just a positive exponential moment. -/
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

lemma loss_phi (z : ℝ) : upperLoss (exp z) ≤ φ (2*z) := by
  unfold upperLoss
  rcases le_total 0 (exp z - 1) with h|h
  · rw [max_eq_right h,φ,two_mul,Real.exp_add]
    nlinarith only [Real.add_one_le_exp z]
  rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0)]
  exact φ_nn _

lemma loss_scaled (hc : 0 < c) (he : 0 ≤ ε) (hb : 2*ε ≤ c) (z : ℝ) :
    upperLoss (exp (ε*z)) ≤ 4*(ε/c)^2 * exp (c*z) := by
  rcases le_total 0 z with h|h
  · apply (loss_phi _).trans
    rw [← mul_assoc]
    have hu := phi_scaled hc (by positivity : 0 ≤ 2*ε) hb (abs_of_nonneg h).le
    apply hu.trans_eq
    ring
  have hl := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos he h)
  rw [upperLoss,max_eq_left (sub_nonpos.mpr hl),zero_pow (by decide : 2 ≠ 0)]
  positivity

lemma phi_either (hc : 0 < c) (he : 0 ≤ ε) (hb : ε ≤ c) (x z : ℝ) :
    φ (ε * max x z) ≤ (ε/c)^2 * (exp (c*z)+exp (c*|x|)) := by
  rw [mul_add]
  rcases le_total x z with h|h
  · rw [max_eq_right h]
    rcases le_total 0 z with hz|hz
    · exact (phi_scaled hc he hb (abs_of_nonneg hz).le).trans (le_add_of_nonneg_right (by positivity))
    have hi : |z| ≤ |x| := by rw [abs_of_nonpos hz,abs_of_nonpos (h.trans hz)]; exact neg_le_neg h
    exact (phi_scaled hc he hb hi).trans (le_add_of_nonneg_left (by positivity))
  rw [max_eq_left h]
  exact (phi_scaled hc he hb le_rfl).trans (le_add_of_nonneg_left (by positivity))

end Normal
end Subthree.Ent
