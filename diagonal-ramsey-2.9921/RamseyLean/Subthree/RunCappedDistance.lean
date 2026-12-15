import Subthree.RunJumpGap

/-! The exponential capped at a positive level is Lipschitz with that level as its constant. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}

lemma cap_diff_le (hf : 0 < F) (x y : ℝ) :
    min F (exp x) - min F (exp y) ≤ F * |x-y| := by
  rcases le_total F (exp y) with h|h
  · rw [min_eq_left h]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans (by positivity)
  let z := min (log F) x
  have hz : exp z = min F (exp x) := by
    rw [show z = min (log F) x by rfl,exp_strictMono.monotone.map_min,exp_log hf]
  rw [min_eq_right h,← hz]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-z)) (Real.exp_pos z).le
  rw [Real.exp_sub,div_mul_cancel₀ _ (Real.exp_pos z).ne'] at he
  calc
    _ ≤ exp z * (z-y) := by linarith only [he]
    _ ≤ exp z * |x-y| := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (show z ≤ x from min_le_right _ _) y).trans (le_abs_self _)) (exp_pos z).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (hz.le.trans (min_le_left _ _)) (abs_nonneg _)

lemma cap_lip (hf : 0 < F) (x y : ℝ) :
    |min F (exp x) - min F (exp y)| ≤ F * |x-y| := by
  rw [abs_sub_le_iff]
  exact ⟨cap_diff_le hf x y,by rw [abs_sub_comm]; exact cap_diff_le hf y x⟩

end Subthree.Run
