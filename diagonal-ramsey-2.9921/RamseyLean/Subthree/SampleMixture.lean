import Subthree.SampleIntensity

/-! Averaging a test against the mixture reduces it to independent draws under each of the column laws. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

lemma blend_scale (n : ℕ) (g : L → ℝ) (a : ℝ) :
    blend n (fun l => g l * a) = blend n g * a := by
  rw [blend,blend,← sum_mul,mul_div_right_comm]

lemma blend_add (n : ℕ) (g h : L → ℝ) :
    blend n (fun l => g l + h l) = blend n g + blend n h := by
  rw [blend,blend,blend,sum_add_distrib,add_div]

lemma mixture (c : L → Column ν) (n : ℕ) (f : (Fin t → V) → ℝ) :
    (draws t ν).mean (fun Y => density n c Y * f Y) =
      (draws t ν).mean f + blend n (fun l => (draws t (c l).law).mean f) := by
  simp only [density,add_mul,one_mul,Weights.mean_add,← blend_scale]
  rw [mean_blend _ _ (fun Y l => (c l).ratio Y * f Y)]
  simp only [Column.iid]

def coefficient (n : ℕ) (c : L → Column ν) (Y : Fin t → V) (l : L) :=
  min (n:ℝ) ((c l).ratio Y) / (n*density n c Y)

lemma coeff_range (hn : 0 < n) (c : L → Column ν) (Y : Fin t → V) (l : L) :
    0 ≤ coefficient n c Y l ∧ coefficient n c Y l ≤ 1 := by
  have he := density_one n c Y
  have hp := zero_lt_one.trans_le he
  refine ⟨div_nonneg (le_min (Nat.cast_nonneg _) ((c l).ratio_nn _)) (by positivity),?_⟩
  rw [coefficient,div_le_one (by positivity)]
  exact (min_le_left _ _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) he)

lemma coeff_sum (hn : 0 < n) (c : L → Column ν) (Y : Fin t → V) :
    ∑ l, coefficient n c Y l ≤ n := by
  have hp := zero_lt_one.trans_le (density_one n c Y)
  unfold coefficient
  rw [← sum_div,div_le_iff₀ (by positivity),← mul_assoc,← sq,density,mul_add,
    blend,mul_div_cancel₀ _ (by positivity)]
  exact (sum_le_sum (s := univ) fun l _ => min_le_right (n:ℝ) ((c l).ratio Y)).trans
    (le_add_of_nonneg_left (by positivity))

end Subthree.Labels.Samples
