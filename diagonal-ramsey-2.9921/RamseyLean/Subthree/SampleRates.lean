import Subthree.SampleBound

/-! Fix the number of draws before taking the graph limit. The remaining bound tends to zero as that number grows. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

lemma cutoff_power (n : ℕ) (ht : 0 < t) :
    ((n:ℝ)^((t:ℝ)⁻¹))^t ≤ (n:ℝ) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),inv_mul_cancel₀ (by positivity),Real.rpow_one]

lemma length_rate (m : ℕ) (D : ℝ) {b : ℕ → ℝ} (hb : Rates.Slow b) (ht : 0 < t) :
    Tendsto (fun n : ℕ => lengthFee m D (b n) / (n:ℝ)^((t:ℝ)⁻¹)) atTop (𝓝 0) :=
  ((Rates.Slow.constant (2*(m:ℝ))).add ((Rates.Slow.constant (2/D^2)).mul hb))
    _ (by positivity)

lemma continuous_bill (k m t : ℕ) (C D B : ℝ) :
    Continuous fun p : ℝ × ℝ => bill k m t C D B p.1 p.2 := by
  unfold bill bulk biasFee
  fun_prop

lemma bill_limit (k m : ℕ) (C D B : ℝ) :
    Tendsto (fun t => bill k m t C D B 0 0) atTop (𝓝 0) := by
  have hl := (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (B^2)).const_mul
    (1+k:ℝ)).const_mul ((1+k:ℝ) * fee C)
  simpa only [bill,bulk,biasFee,mul_zero,Real.sqrt_zero,add_zero] using hl.sqrt.const_mul D

end Subthree.Labels.Samples
