import Subthree.PivotBounded

/-! A fourth and an eighth moment suffice to discard the large columns after multiplying two factors. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

def cut (y : W → Vec J) (B : ℝ) (w : W) := if ‖y w‖ ≤ B then y w else 0

omit [Fintype W] in
lemma cut_le (y : W → Vec J) (hb : 0 ≤ B) (w : W) : ‖cut y B w‖ ≤ B := by
  unfold cut
  split
  · assumption
  rwa [norm_zero]

omit [Fintype W] in
lemma cut_error (x : W → Vec I) (y : W → Vec J) (e : I × J ≃ L) (hb : 0 ≤ B) (w : W) :
    B^2 * ‖paired e x y w - paired e x (cut y B) w‖^2 ≤ ‖x w‖^4 + ‖y w‖^8 := by
  unfold paired cut
  split
  · rw [sub_self,norm_zero]
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  next h =>
    have hz : Tensor.box e (x w) (0 : Vec J) = 0 := by
      apply norm_eq_zero.mp
      rw [box_norm,norm_zero,mul_zero]
    rw [hz,sub_zero,box_norm]
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hb (le_of_not_ge h) 2) (sq_nonneg _)).trans
    nlinarith only [sq_nonneg (‖x w‖^2-‖y w‖^4),sq_nonneg (‖x w‖^2),sq_nonneg (‖y w‖^4)]

lemma cut_bound (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (e : I × J ≃ L)
    (hb : 0 < B) :
    ‖analysis μ (paired e x y) - analysis μ (paired e x (cut y B))‖^2 ≤
      (μ.mean (fun w => ‖x w‖^4) + μ.mean (fun w => ‖y w‖^8))/B^2 := by
  rw [← analysis_sub,analysis_norm,le_div_iff₀' (by positivity),← Weights.mean_scale,
    ← Weights.mean_add]
  exact μ.mean_mono (cut_error x y e hb.le)


end Pivot

end Residual

end Subthree.Frob
