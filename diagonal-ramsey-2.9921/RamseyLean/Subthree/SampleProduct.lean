import Subthree.SampleAverage

/-! First and second moments under the product density and the exact likelihood of a message. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}

lemma estimate_square (ν : Weights V) {f : V → ℝ} (hf : ∀ y, |f y| ≤ B) (ht : 0 < t) :
    (draws t ν).mean (fun Y => estimate f Y ^ 2) ≤ B^2/t + (ν.mean f)^2 := by
  have he := ν.mean_le fun y => (sq_abs (f y)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (hf y) 2)
  unfold estimate
  simp only [div_pow]
  simp only [div_eq_mul_inv,Weights.mean_right,sum_square]
  field_simp
  nlinarith only [he,sq_nonneg (ν.mean f)]

def Column.ratio (c : Column ν) (Y : Fin t → V) := ∏ i, c.h (Y i)

lemma Column.ratio_nn (c : Column ν) (Y : Fin t → V) : 0 ≤ c.ratio Y :=
  prod_nonneg fun _ _ => c.nn _

lemma Column.iid (c : Column ν) (t : ℕ) (g : (Fin t → V) → ℝ) :
    (draws t ν).mean (fun Y => c.ratio Y * g Y) = (draws t c.law).mean g := by
  simp only [Weights.mean,draws,law,ratio,prod_mul_distrib,mul_assoc]

lemma Column.ratio_mean (c : Column ν) (t : ℕ) :
    (draws t ν).mean c.ratio = 1 := by
  simpa only [mul_one,Weights.mean_const] using c.iid t (fun _ => 1)

end Subthree.Labels.Samples
