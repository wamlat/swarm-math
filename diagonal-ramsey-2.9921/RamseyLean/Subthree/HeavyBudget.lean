import Subthree.HeavyShort

/-! The next barrier has room for the logarithmic cost of a short line. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma barrier_step (hn : 0 < n) (hd : 0 < d) :
    (n:ℝ)*barrier n (d+1) = Rates.ell n ^ 2 * barrier n d := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold barrier
  rw [Nat.add_sub_cancel,show 2*d = 2+2*(d-1) by omega,pow_add,pow_succ (n:ℝ)]
  field_simp

def room (n d : ℕ) (C : ℝ) := ((d:ℝ)+5) / speed C < Rates.ell n

lemma eventual_room (C : ℝ) (d : ℕ) : ∀ᶠ n in atTop, room n d C :=
  Rates.ell_limit.eventually (eventually_gt_atTop _)

lemma Family.slot_budget (hf : Family μ u n k C) (hd : 0 < d) (hr : room n d C)
    {b : Fin d → L} (hb : frequency μ u b ≤ barrier n d) (i : Fin (d+1))
    {S : Finset L} (hs : S.card ≤ n) :
    ∑ l ∈ S, frequency μ u (putSlot b i l) < n * barrier n (d+1) := by
  have he := Rates.ell_pos n
  have hh : (d:ℝ) * log n + 5 < speed C * Rates.ell n ^ 2 := by
    have h := (div_lt_iff₀ (speed_pos hf.constant)).mp hr
    apply lt_of_le_of_lt _ (show ((d:ℝ)+5)*Rates.ell n < speed C * Rates.ell n ^ 2 by
      nlinarith only [mul_lt_mul_of_pos_right h he])
    unfold Rates.ell
    nlinarith only [Rates.log_nn n,Nat.cast_nonneg (α := ℝ) d]
  apply lt_of_mul_lt_mul_left _ (speed_pos hf.constant).le
  rw [barrier_step hf.power hd,← mul_assoc]
  exact (hf.slot_cost hb i hs).trans_lt (mul_lt_mul_of_pos_right hh (barrier_pos hf.power d))

end Subthree.Labels
