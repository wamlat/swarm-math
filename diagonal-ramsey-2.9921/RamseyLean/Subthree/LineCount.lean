import Subthree.LineMessages

/-! Quantitative line estimate with an arbitrary number of samples in each batch. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

def frequency (μ : Weights W) (u : W → L → ℝ) (a : Fin d → L) :=
  μ.mean (monomial u a)

theorem Lines.discount (h : Lines w) (hf : Family μ u n k C) (ht : 2*t^d ≤ n) :
    speed C * ((↑t:ℝ)^d / (2*capacity n k ^ d) *
      (∑ b, frequency μ u b * w b)) ≤
      (d:ℝ)*t * log (↑(Fintype.card L) + 1) + log 5 := by
  have h1 : t^d ≤ n := by omega
  have he := alphabet_bound (fun x => batches d t (readLabel hf x))
    (fun x y => speed C * hits u w x y) (fun y => h.forecast_exp hf y h1)
  have hl := log_le_log (exp_pos _) he
  simp only [Weights.mean_scale,log_exp,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hl
  rw [log_mul (by positivity) (by norm_num),log_pow,log_pow,← mul_assoc] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ (speed_pos hf.constant).le
  have hu := μ.mean_mono fun x => h.gain hf x ht
  rw [Weights.mean_scale,Coupling.mean_sum _ _ (fun b x => monomial u b x * w b)] at hu
  simpa only [frequency,Weights.mean_right] using hu

end Subthree.Labels
