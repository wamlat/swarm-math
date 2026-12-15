import Subthree.RecoveryScale

/-! A dimension-independent bound for the normalized discrepancy of the mixed covariance. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)

def delta (a : A) := ‖U.gap a‖ / (m:ℝ)

lemma delta_nonneg (a : A) : 0 ≤ U.delta a := div_nonneg (norm_nonneg _) U.size.le

lemma gram_bound (a : A) :
    ‖encode (D.part a) (D.part a) (kernel (U.input a)) - (U.factors a).E 0‖ ≤
      (m:ℝ) * U.delta a := by
  rw [delta,mul_div_cancel₀ _ U.size.ne']
  exact U.gram_gap a

theorem delta_bound (hb : 0 ≤ b) (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ)) (a : A) :
    U.delta a ^ 2 ≤ (2+2*(b/δ)) * ‖U.deviation Unit a (fun _ => 1)‖^2 +
      2 * ‖U.deviation (Option Bool) a (fun _ => 1)‖^2 +
      ‖U.deviation Corners a (fun _ => 1)‖^2 / 4 := by
  have hp : ‖U.p a‖^2 ≤ b/δ * (m:ℝ) := by
    have h := retained_mass (U.quad a) (Real.sqrt_pos.mpr U.size) U.threshold hy
    rwa [Real.sq_sqrt U.size.le] at h
  rw [delta,div_pow,gap_energy]
  exact divide_energy (size_lower U.size) (div_nonneg hb U.threshold.le)
    (sq_nonneg _) (pluck_le (singles I J) _) (pluck_le (triples I J) _)
    (pluck_le (quads I J) _) (cross_error U.size (U.bias a) (U.cubic a) hp)

end Coordinates

end Subthree.Frob.Residual.Retain
