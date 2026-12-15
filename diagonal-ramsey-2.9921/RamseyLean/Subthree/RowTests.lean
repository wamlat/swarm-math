import Subthree.HomogeneousSlots

/-! Sign tests turn a zero first absolute moment into a zero second
moment with a bounded fourth moment. Squared tests also control products. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

open Overlaps
variable {W V : Type} [Fintype W] [Fintype V]
  (μ : Weights W) (T : W → Vec I)

lemma mean_dominated {f g u : W → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, u i ^ 2 ≤ f i * g i) :
    μ.mean u ^ 2 ≤ μ.mean f * μ.mean g := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (μ.nonneg i) (hf i)
  · exact fun i _ => mul_nonneg (μ.nonneg i) (hg i)
  intro i _
  rw [mul_pow,mul_mul_mul_comm (μ.mass i) (f i), ← pow_two]
  exact mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)

lemma fourth_abs (x : ℝ) : (x^2)^2 ≤ |x| * (1+x^4) := by
  rw [← pow_mul, ← Even.pow_abs (by decide : Even 4) x]
  change |x|^4 ≤ |x| * (1+ |x|^4)
  rw [show |x|^4 = |x| * |x|^3 by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total |x| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  exact (le_mul_of_one_le_left (by positivity) h).trans (le_add_of_nonneg_left zero_le_one)

lemma sign_control (u : W → ℝ) :
    μ.mean (fun i => (u i)^2) ^ 2 ≤
      μ.mean (fun i => Observe.signOf (u i) * u i) * (1 + μ.mean (fun i => (u i)^4)) := by
  simp only [Observe.sign_abs]
  have h := mean_dominated μ (fun i => abs_nonneg (u i))
    (fun i => show 0 ≤ 1+u i ^4 by positivity) (fun i => fourth_abs (u i))
  rwa [Weights.mean_add,Weights.mean_const] at h

lemma masked_cs (u v f : W → ℝ) {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    μ.mean (fun i => f i * (u i * v i)) ^ 2 ≤
    (M^2 * μ.mean (fun i => u i ^ 2)) * μ.mean (fun i => v i ^ 2) := by
  rw [← μ.mean_scale (M^2)]
  refine mean_dominated μ (fun _ => by positivity) (fun _ => by positivity) ?_
  intro i
  rw [mul_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hf i).trans (le_abs_self _)))
      (sq_nonneg _)) (sq_nonneg _)

end Tensor
end Subthree.Frob
