import Subthree.RemovedMass

/-! A second order exponential remainder from the nonnegative majorant series. -/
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

lemma phi_majorant {z m u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hb : u ≤ 1)
    (hz : |z| ≤ u*m) : φ z ≤ u^2 * exp m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (show φ m ≤ exp m by
    unfold φ; linarith only [hm]) (sq_nonneg u))
  apply hasSum_le _ (phi_series z) ((phi_series m).mul_left _)
  intro i
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (le_abs_self _).trans
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) hz _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hu hb (Nat.le_add_left 2 i)) (by positivity)

lemma phi_scaled {x y ε c : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (hb : ε ≤ c)
    (hx : |x| ≤ y) : φ (ε*x) ≤ (ε/c)^2 * exp (c*y) := by
  apply phi_majorant (mul_nonneg hc.le ((abs_nonneg _).trans hx)) (div_nonneg he hc.le)
    ((div_le_one hc).mpr hb)
  rw [abs_mul,abs_of_nonneg he,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  exact mul_le_mul_of_nonneg_left hx he

end Normal
end Subthree.Ent
