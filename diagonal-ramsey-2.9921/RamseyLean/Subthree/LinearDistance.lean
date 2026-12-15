import Subthree.BandProductLoss

/-! The trace norm of the linear correction is controlled by the two Hilbert space errors. -/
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

def q (n : ℝ) (F : Matrix I I ℝ) (T : W → V → ℝ) (w : W) (y : V) :=
  D.linear n F w (response μ x T y)

lemma q_encode (hn : 0 ≤ n) (hf : IsProj F) (ν : Weights V) (T : W → V → ℝ) :
    encode μ ν (D.q n F T) =
      n • (encode μ μ (D.product (projected x F)) * encode μ μ (projected x F)) *
        encode μ ν T := by
  have he : D.q n F T = Weighted.comp μ (D.gain n (projected x F)) T :=
    funext fun w => funext (D.linear_kernel hn hf T w)
  rw [he,encode_comp,D.gain_encode]

def error (F : Matrix I I ℝ) :=
    ‖encode μ μ (D.product (projected x F)) - encode μ μ D.N‖ * ‖encode μ μ (projected x F)‖ +
    ‖encode μ μ D.N‖ * ‖encode μ μ (projected x F) - encode μ μ (kernel x)‖

theorem linear_distance (h : D.Cut n t F) (ho : Weighted.Op μ ν T b) (hb : 0 ≤ b) :
    nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T)) ≤ √b * (n * D.error F) := by
  rw [D.q_encode h.power.le h.projection,D.q₀_encode]
  conv_lhs => arg 1; rhs; rw [← Matrix.smul_mul]
  unfold error
  apply post_difference (encode_op ho hb) (Real.sqrt_nonneg _) h.power.le


end Band

end Residual

end Subthree.Frob
