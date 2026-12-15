import Subthree.SampleMixture

/-! Conditioned on any message, the truncated weighted sum has a uniform second moment. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def posterior (u : W → L → ℝ) (n : ℕ) (c : L → Column ν) (Y : Fin t → V) :=
  linear u (coefficient n c Y)

def fee (C : ℝ) := momentBound (speed C) 5 2

lemma fee_nn (C : ℝ) : 0 ≤ fee C := by unfold fee momentBound; positivity

lemma posterior_moment (hf : Family μ u n k C) (c : L → Column ν) (Y : Fin t → V) :
    μ.mean (fun x => posterior u n c Y x ^ 2) ≤ fee C := by
  have hl := speed_pos hf.constant
  have he := fractional hf.nonneg _ (fun l => (coeff_range hf.power c Y l).1)
    (fun l => (coeff_range hf.power c Y l).2) hf.power (coeff_sum hf.power c Y)
    hl hf.small_exp
  have hh (x : W) : 0 ≤ posterior u n c Y x :=
    sum_nonneg fun l _ => mul_nonneg (coeff_range hf.power c Y l).1 (hf.nonneg x l)
  have ha : μ.mean (fun x => exp (speed C * |posterior u n c Y x|)) ≤ 5 := by
    simp only [fun x => abs_of_nonneg (hh x)]
    exact he
  simpa only [fee,sq_abs] using moment_of_exp hl ha 2

omit [Fintype W] in
lemma posterior_eq (hn : 0 < n) (u : W → L → ℝ) (c : L → Column ν)
    (Y : Fin t → V) (x : W) :
    density n c Y * posterior u n c Y x =
      (∑ l, min (n:ℝ) ((c l).ratio Y) * u x l) / n := by
  have hp := zero_lt_one.trans_le (density_one n c Y)
  rw [posterior,linear,mul_sum,sum_div]
  apply sum_congr rfl
  intro l _
  unfold coefficient
  field_simp

end Subthree.Labels.Samples
