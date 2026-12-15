import Subthree.RunDeletionReduction

/-! Averaging two masked Gram entries with the same weight on both rows gives a sum of squares. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

lemma loss_columns (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (h : W → ℝ)
    (y z : V) :
    0 ≤ (Wick.squared μ).mean (fun w => h w.1 * h w.2 *
      ((ν.mass y * L w.1 y * L w.2 y) * (ν.mass z * L w.1 z * L w.2 z))) := by
  let u (w : W) := h w * L w y * L w z
  have he (w : W × W) : h w.1 * h w.2 *
      ((ν.mass y * L w.1 y * L w.2 y) * (ν.mass z * L w.1 z * L w.2 z)) =
      ν.mass y * ν.mass z * (u w.1 * u w.2) := by unfold u; ring
  simp_rw [he]
  rw [Weights.mean_scale,Wick.squared_mean μ (fun x v => u x * u v),Weights.avg_rows]
  simp only [Weights.mean_scale,Weights.mean_right]
  exact mul_nonneg (mul_nonneg (ν.nonneg y) (ν.nonneg z)) (mul_self_nonneg _)

lemma loss_cross (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (h : W → ℝ) (r : ℝ)
    (S T : Finset V) :
    0 ≤ (Wick.squared μ).mean (fun w => h w.1 * h w.2 *
      (masked ν L r S w.1 w.2 * masked ν L r T w.1 w.2)) := by
  simp only [masked,div_mul_div_comm]
  simp only [← mul_div_assoc]
  simp only [div_eq_mul_inv,Weights.mean_right]
  apply mul_nonneg _ (inv_nonneg.mpr (mul_self_nonneg _))
  simp only [sum_mul,mul_sum,mean_fin]
  exact sum_nonneg fun y _ => sum_nonneg fun z _ => loss_columns μ ν L h z y

end Subthree.Labels
