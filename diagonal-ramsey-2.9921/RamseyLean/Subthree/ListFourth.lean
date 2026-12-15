import Subthree.DualFrame

/-! Cut the linear statistic at a positive threshold. The fourth moment controls its tail, including fractional labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

lemma fourth_cut {f t δ : ℝ} (hf : 0 ≤ f) (hu : f ≤ 1) (hδ : 0 < δ) :
    f*t ≤ δ*f + (δ^3)⁻¹ * t^4 := by
  rcases le_total t δ with ht | ht
  · rw [mul_comm f]
    exact (mul_le_mul_of_nonneg_right ht hf).trans (le_add_of_nonneg_right (by positivity))
  have hp := hδ.le.trans ht
  apply le_add_of_nonneg_of_le (by positivity)
  apply (mul_le_of_le_one_left hp hu).trans
  rw [le_inv_mul_iff₀ (by positivity),pow_succ t 3]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le ht _) hp

lemma list_fourth {f : W → L → ℝ} (hf : Labels.Family μ f n k C)
    (u : W → L → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (n:ℝ)⁻¹ * μ.mean (fun w => ∑ l, f w l * u w l) ≤
      δ * k + (δ^3)⁻¹ * ((n:ℝ)⁻¹ * μ.mean (fun w => ∑ l, (u w l)^4)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hf.power
  have h (w : W) : (∑ l, f w l * u w l) ≤
      δ * ((k:ℝ)*n) + (δ^3)⁻¹ * ∑ l, (u w l)^4 := by
    refine (sum_le_sum (fun l _ => fourth_cut (t := u w l) (hf.nonneg w l)
      (hf.one w l) hδ)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using hf.length w) hδ.le) le_rfl
  have hm := μ.mean_mono h
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_scale] at hm
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
  rw [mul_add,mul_left_comm (n:ℝ)⁻¹ ((δ^3)⁻¹),← mul_assoc δ,
    mul_comm (δ * k),inv_mul_cancel_left₀ hp.ne']

end Quad
end Subthree.Frob
