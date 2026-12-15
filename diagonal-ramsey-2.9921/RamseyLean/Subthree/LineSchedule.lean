import Subthree.LineCount

/-! Choose batches just large enough to beat the logarithmic loss at each fixed arity. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def bitCost (n k d : ℕ) : ℝ := d * labelCost n k + log 5

def widthAt (n k d : ℕ) := ⌈Rates.ell n ^ (2*d+1) * bitCost n k d⌉₊

lemma bits_pos (n k d : ℕ) : 0 < bitCost n k d :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (Rates.label_pos n k))
    (Real.log_pos (by norm_num))

lemma width_one (n k d : ℕ) : 1 ≤ (widthAt n k d:ℝ) := by
  have hp : 0 < widthAt n k d :=
    Nat.ceil_pos.mpr (mul_pos (pow_pos (Rates.ell_pos _) _) (bits_pos _ _ _))
  exact_mod_cast hp

lemma width_slow (k d : ℕ) : Rates.Slow (fun n => (widthAt n k d:ℝ)) := by
  have hb : Rates.Slow (fun n => bitCost n k d) :=
    ((Rates.Slow.constant (d:ℝ)).mul (Rates.slow_label k)).add (Rates.Slow.constant _)
  apply (((Rates.slow_ell.pow (2*d+1)).mul hb).add (Rates.Slow.constant 1)).smaller
  exact Eventually.of_forall fun n => ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one
    (mul_nonneg (pow_nonneg (Rates.ell_pos n).le _) (bits_pos n k d).le)).le⟩

lemma width_small (k d : ℕ) : ∀ᶠ n in atTop, 2*widthAt n k d^d ≤ n := by
  have hl := ((Rates.Slow.constant 2).mul ((width_slow k d).pow d)).div_nat.zero
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hp
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < n)).mp hn
  rw [one_mul] at h
  exact_mod_cast h.le

end Subthree.Labels
