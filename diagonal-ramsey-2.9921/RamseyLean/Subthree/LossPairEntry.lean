import Subthree.LossPairCharge

/-! A permitted pair has small joint frequency on the first row. The remaining two factors are controlled by a sum of squares. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

lemma pair_entry_cost (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hu : Family ν u n r H) (l q : I) :
    (Wick.squared μ).mean (fun w => pairLoss f g (freePair (peak μ f g n) n) w l q) *
      joint ν n u u l q ≤ |pairLevel n|/(n:ℝ)^2 *
      (joint μ n g g l q ^ 2 + joint ν n u u l q ^ 2) := by
  by_cases hp : freePair (peak μ f g n) n l q
  · rw [pair_mean hf.power _ _ _ hp]
    have ht : joint μ n f f l q ≤ |pairLevel n| := by
      have ht : ¬pairLevel n ≤ peak μ f g n l q := fun h => hp (Or.inr h)
      exact (le_max_left _ _).trans ((lt_of_not_ge ht).le.trans (le_abs_self _))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul ht _ (mul_nonneg (hg.joint_bound hg _ _).1
      (hu.joint_bound hu _ _).1) (abs_nonneg _)
    generalize joint μ n g g l q = x
    generalize joint ν n u u l q = y
    nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  rw [pair_off _ _ _ hp,zero_mul]
  positivity

end Subthree.Labels
