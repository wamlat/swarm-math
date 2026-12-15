import Subthree.CubicTrace

/-! The selected mass cubed is bounded by a constant times the signal in the linear test. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

def signal (r : ℝ) :=
  r * ⟪encode μ μ D.N, encode μ μ (kernel x) * encode μ μ (kernel x)⟫

lemma signal_nn (hr : 0 ≤ r) : 0 ≤ D.signal r :=
  mul_nonneg hr (trace_second (encode_positive μ D.N_positive) (encode_positive μ (kernel_positive x)))

theorem mass_cube (hp : Prior μ x n d b a C) (hd : 0 ≤ d) (hr : n ≤ r) :
    D.mass^3 ≤ ‖encode μ μ D.N‖^2 * d * D.signal r := by
  have hn := encode_positive μ D.N_positive
  have hx := encode_positive μ (kernel_positive x)
  have he := cubic_trace hn hx
  have hu : ⟪encode μ μ D.N,encode μ μ (kernel x)⟫ = D.mass := by
    rw [encode_inner,← Weights.avg_rows,D.N_mass]
  rw [hu,encode_kernel_trace] at he
  apply he.trans
  have hs := (μ.mean_le hp.size).trans (mul_le_mul_of_nonneg_left hr hd)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    (trace_second hn hx)).trans_eq
  unfold signal
  ring


end Band

end Residual

end Subthree.Frob
