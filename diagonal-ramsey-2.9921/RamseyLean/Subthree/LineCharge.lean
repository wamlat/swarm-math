import Subthree.LineSchedule

/-! The logarithmic cost times the threshold factor fits within the number of choices. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

lemma Lines.charge (h : Lines w) (hf : Family μ u n k C) (hd : 2 ≤ d)
    (ht : 2*widthAt n k d^d ≤ n) :
    speed C * ((widthAt n k d:ℝ)^d / (2*capacity n k ^ d) *
      (∑ b, frequency μ u b * w b)) * Rates.ell n ^ (2*d+1) ≤
      (widthAt n k d:ℝ)^d := by
  let t := (widthAt n k d:ℝ)
  have he := width_one n k d
  have hl : log ((Fintype.card L:ℝ) + 1) ≤ labelCost n k := by
    simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using alphabet hf
  have hh : d*t*log ((Fintype.card L:ℝ) + 1) + log 5 ≤ t * bitCost n k d := by
    unfold bitCost
    rw [mul_add,mul_left_comm t (d:ℝ) _,← mul_assoc (d:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by unfold t; positivity))
      (le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) he)
  have hs : Rates.ell n ^ (2*d+1) * bitCost n k d ≤ t := Nat.le_ceil _
  apply (mul_le_mul_of_nonneg_right ((h.discount hf ht).trans hh)
    (pow_nonneg (Rates.ell_pos _).le _)).trans
  rw [mul_assoc,mul_comm (bitCost n k d)]
  exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans he)).trans
    ((sq t).symm.le.trans (pow_le_pow_right₀ he hd))

end Subthree.Labels
