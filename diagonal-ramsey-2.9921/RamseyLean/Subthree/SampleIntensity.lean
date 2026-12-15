import Subthree.SampleLikelihoodTail

/-! Mixing the label laws with the original product law gives a density of bounded total mass. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def blend (n : ℕ) (g : L → ℝ) := (∑ l, g l) / (n:ℝ)^2

lemma blend_le {g h : L → ℝ} (n : ℕ) (hl : ∀ l, g l ≤ h l) : blend n g ≤ blend n h :=
  div_le_div_of_nonneg_right (sum_le_sum fun l _ => hl l) (sq_nonneg _)

lemma blend_const (hf : Family μ u n k C) (hs : 0 ≤ s) :
    blend n (fun _ : L => s) ≤ k*s := by
  have hn := hf.power
  rw [blend,sum_const,card_univ,nsmul_eq_mul,div_le_iff₀ (by positivity)]
  rw [mul_right_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf.size) hs

lemma mean_blend (μ : Weights W) (n : ℕ) (f : W → L → ℝ) :
    μ.mean (fun x => blend n (f x)) = blend n (fun l => μ.mean fun x => f x l) := by
  unfold blend
  simp only [div_eq_mul_inv,
    Weights.mean_right,mean_fin]

def density (n : ℕ) (c : L → Column ν) (Y : Fin t → V) :=
  1 + blend n fun l => (c l).ratio Y

lemma density_one (n : ℕ) (c : L → Column ν) (Y : Fin t → V) :
    1 ≤ density n c Y := le_add_of_nonneg_right
  (div_nonneg (sum_nonneg fun _ _ => Column.ratio_nn _ _) (sq_nonneg _))

lemma density_mean (hf : Family μ u n k C) (c : L → Column ν) (t : ℕ) :
    (draws t ν).mean (density n c) ≤ 1+k := by
  unfold density
  rw [Weights.mean_add,Weights.mean_const,mean_blend _ _ (fun Y l => (c l).ratio Y)]
  simp only [Column.ratio_mean]
  simpa only [mul_one] using add_le_add_right (blend_const hf zero_le_one) 1

end Subthree.Labels.Samples
