import Subthree.LineGain

/-! A finite message costs at most its log alphabet size in any uniform exponential estimate. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

lemma alphabet_bound (p : W → Weights A) (g : W → A → ℝ)
    (h : ∀ a, μ.mean (fun x => exp (g x a)) ≤ C) :
    exp (μ.mean (fun x => (p x).mean (g x))) ≤ ↑(Fintype.card A) * C := by
  apply (exp_mean _ _).trans
  apply le_trans (b := μ.mean (fun x => ∑ a, exp (g x a)))
  · apply Weights.mean_mono
    intro x
    apply (exp_mean _ _).trans
    exact sum_le_sum fun a _ => mul_le_of_le_one_left (exp_pos _).le ((p x).mass_le_one a)
  rw [Coupling.mean_sum _ _ (fun a x => exp (g x a))]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun a _ => h a

lemma Family.small_exp (hf : Family μ u n k C) (T : Finset L) (ht : T.card ≤ n) :
    μ.mean (fun x => exp (speed C * partialSum u T x)) ≤ 5 := by
  rw [show (5:ℝ) = 1 + 4 * 1 by norm_num]
  apply exp_power (ps_nn hf.nonneg _) le_rfl hf.constant
  simpa only [one_mul] using hf.tails T ht

lemma Lines.forecast_exp (h : Lines w) (hf : Family μ u n k C)
    (y : Fin d → Fin t → Option L) (ht : t^d ≤ n) :
    μ.mean (fun x => exp (speed C * hits u w x y)) ≤ 5 := by
  exact fractional hf.nonneg (forecast w y) (h.forecast_pos y)
    (fun _ => min_le_left _ _) hf.power ((h.forecast_size y).trans (by exact_mod_cast ht))
    (speed_pos hf.constant) hf.small_exp

end Subthree.Labels
