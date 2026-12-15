import Subthree.SignalMoment

/-! Elementary cutoff identities for two possibly distinct lists. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

def smallPos (δ x : ℝ) := if 0 < x ∧ x ≤ δ then x else 0

lemma smallPos_nn (δ x : ℝ) : 0 ≤ smallPos δ x := by
  unfold smallPos
  split
  · exact (by assumption : 0 < x ∧ x ≤ δ).1.le
  · exact le_rfl

lemma smallPos_le (hδ : 0 ≤ δ) (x : ℝ) : smallPos δ x ≤ δ := by
  unfold smallPos
  split
  · exact (by assumption : 0 < x ∧ x ≤ δ).2
  · exact hδ

lemma smallPos_square (δ x : ℝ) : smallPos δ x ^ 2 ≤ x^2 := by
  unfold smallPos
  split
  · exact le_rfl
  · simpa using sq_nonneg x

lemma smallPos_mixed (x y δ : ℝ) :
    x * (if y ≤ δ then y else 0) ≤
      x * smallPos δ y + max (-x) 0 ^ 2 + max (-y) 0 ^ 2 := by
  by_cases hy : 0 < y ∧ y ≤ δ
  · rw [smallPos,ite_eq_left hy,ite_eq_left hy.2]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [smallPos,ite_eq_right hy,mul_zero,zero_add]
  split
  next hd =>
    have hy' := le_of_not_gt (fun h => hy ⟨h,hd⟩)
    rcases le_total 0 x with hx|hx
    · exact (mul_nonpos_of_nonneg_of_nonpos hx hy').trans (by positivity)
    rw [max_eq_left (neg_nonneg.mpr hx),max_eq_left (neg_nonneg.mpr hy')]
    nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  next => rw [mul_zero]; positivity

lemma positive_energy (hop : Op ν μ (Weighted.flip L) B) (hB : 0 ≤ B)
    (hf : Family μ f n k C) (δ : ℝ) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, smallPos δ (signal μ L f y l) ^ 2) ≤ B*k :=
  (mul_le_mul_of_nonneg_left (ν.mean_mono (fun y =>
    sum_le_sum (s := univ) (fun l _ => smallPos_square δ (signal μ L f y l))))
      (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans (signal_energy hop hB hf)

end Subthree.Labels
