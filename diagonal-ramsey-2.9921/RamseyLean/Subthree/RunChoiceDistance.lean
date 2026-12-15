import Subthree.PathChoiceBound

/-! The difference of scores on one ordered choice is at most the sum of the two absolute errors over all leaders. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}

def choiceScore {I : Type} (j : Bool) (t x : ℝ) (f : Bool → I → ℝ) (a : Fin k → I) :=
  x - ∑ l, (f j (a l) + t * f (!j) (a l))

lemma score_distance (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ℝ)
    (f g : Bool → ℕ → ℝ) (ha : a ∈ choices (range n) k) :
    |choiceScore j t x f a - choiceScore j t x g a| ≤
      (∑ l ∈ range n, |f j l - g j l|) + ∑ l ∈ range n, |f (!j) l - g (!j) l| := by
  simp only [choiceScore,sum_add_distrib,← mul_sum,sub_sub_sub_cancel_left]
  rw [abs_sub_comm,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht.1]
  exact add_le_add (choice_distance _ ha _ _)
    ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (choice_distance _ ha _ _))

end Subthree.Run
