import Subthree.RunBulkLimit

/-! At fixed deletion threshold each loss is bounded, so a fixed tuple changes the score by at most the sum of its caps. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}

lemma remove_bound {I : Type} (a : Fin k → I) (j : Bool)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ℝ) {v : Bool → I → ℝ} {A : Bool → ℝ}
    (hv : ∀ b l, |v b l| ≤ A b) :
    |choiceScore j t x v a| ≤ |x| + k * (A j + A (!j)) := by
  apply (abs_sub _ _).trans
  apply add_le_add_right
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : Fin k, (A j + A (!j))) _ (by simp [mul_add])
  apply sum_le_sum
  intro l _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht.1]
  exact add_le_add (hv _ _) ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hv _ _))

lemma Reading.sum_bound {I : Type} (z : Reading) (j c : Bool) (hf : 1 ≤ F) (x A : ℝ)
    (ha : 0 ≤ A) (T : Finset (Fin k → I)) (hc : T.card ≤ n^k)
    (v : (Fin k → I) → ℝ) (hv : ∀ a ∈ T, |v a| ≤ |x| + A) :
    |∑ a ∈ T, z.eval j F c (v a)| ≤ bulk k n F A x := by
  have hp := zero_lt_one.trans_le hf
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (a) (h : a ∈ T) := (z.bound hf j c (v a)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hv a h) 1) hp.le)
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end Subthree.Run
