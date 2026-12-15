import Subthree.SecondTrace

/-! Cut a rectangular kernel using one twelfth moment. Track the Frobenius error at the fifth power of the cutoff. -/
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

variable {ρ : Weights I} {Y : I → W → ℝ} {Z : I → V → ℝ} {t D H : ℝ}

def clip (t z : ℝ) := if |z| ≤ t then z else 0

lemma clip_le (ht : 0 ≤ t) (z : ℝ) : |clip t z| ≤ t := by
  unfold clip
  split
  · assumption
  rwa [abs_zero]

lemma clip_square (ht : 0 ≤ t) (z : ℝ) : t^10 * (z-clip t z)^2 ≤ |z|^12 := by
  unfold clip
  split
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  next hu =>
    rw [sub_zero,show 12 = 10 + 2 from rfl,pow_add,sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (not_le.mp hu).le _) (sq_nonneg _)

lemma clip_error (ht : 0 ≤ t) (h : ρ.mean (fun i => ν.mean fun y => |Z i y|^12) ≤ C) :
    t^5 * ‖encode ρ ν Z - encode ρ ν (fun i y => clip t (Z i y))‖ ≤ √C := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul,← encode_sub,encode_norm,Mixed.err,← Weights.mean_scale]
  apply le_trans _ h
  apply ρ.mean_mono
  intro i
  rw [← Weights.mean_scale]
  exact ν.mean_mono (fun y => clip_square ht (Z i y))


end Residual

end Subthree.Frob
