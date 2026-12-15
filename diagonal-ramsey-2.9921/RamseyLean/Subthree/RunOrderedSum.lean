import Subthree.RunChoiceDistance

/-! Control any subset of the ordered tests by a common quantity, independently of their colour and mark events. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}

def Reading.total {I : Type} (j : Bool) (t F : ℝ) (c : Bool) (x : ℝ)
    (f : Bool → I → ℝ) (T : Finset (Fin k → I)) (z : Reading) :=
  ∑ a ∈ T, z.eval j F c (choiceScore j t x f a)

lemma choice_sum_le {h : (Fin k → ℕ) → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hs : T ⊆ choices (range n) k) (hb : ∀ a ∈ T, |h a| ≤ M) :
    |∑ a ∈ T, h a| ≤ (n:ℝ)^k * M := by
  have hh := (card_le_card hs).trans (choices_bound _ _)
  rw [card_range] at hh
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hm

lemma Reading.total_distance (z : Reading) (j c : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : 1 ≤ F) (x : ℝ) (f g : Bool → ℕ → ℝ) (hs : T ⊆ choices (range n) k) :
    |z.total j t F c x f T - z.total j t F c x g T| ≤
      F * (Prefix.gap k n (f j) (g j) + Prefix.gap k n (f (!j)) (g (!j))) := by
  have hp := zero_lt_one.trans_le hf
  rw [total,total,← sum_sub_distrib,Prefix.gap,Prefix.gap,← mul_add,mul_left_comm]
  apply choice_sum_le (by positivity) hs
  intro a ha
  exact (z.lip hf _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (score_distance j ht x f g (hs ha)) hp.le)

end Subthree.Run
