import Subthree.RunLikelihoodTransfer

/-! A centered quadratic exponential is an explicit scalar times the likelihood of a changed normal variance. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}

def width (x : ℝ) := (√(1-x))⁻¹

lemma width_pos (hx : x < 1) : 0 < width x := inv_pos.mpr (sqrt_pos.mpr (sub_pos.mpr hx))

lemma centered_density (hx : x < 1) (z : ℝ) :
    exp (x * (z^2 - 1) / 2) = exp (Regular.f x / 2) * Rescale.weight (width x) z := by
  have h := sub_pos.mpr hx
  rw [Rescale.weight,width,inv_inv,inv_pow,Real.sq_sqrt h.le,inv_inv,
    ← Real.exp_log (Real.sqrt_pos.mpr h),Real.log_sqrt h.le,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold Regular.f
  ring

lemma stretch_mean (h : ∀ i, 0 < a i) : HasMean (stdLaw I) (stretch a) 1 := by
  have hs := (Ent.Normal.integral (fun _ : I => 0) h).mass
  simpa [slide,surplus,gain] using hs

end Chaos

end Subthree.Frob.Residual.Retain
