import Subthree.WordRangeCount

/-! In an average with two predicted counts, the first can be replaced exactly by the observed count. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L I J : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype J]
  {μ : Weights W} {u v : W → L → ℝ} {G : L → L → Prop}
  {a : I → L} {b : J → L}

lemma product_count (μ : Weights W) (f g : W → I → ℝ) (u v : W → J → ℝ) :
    (Wick.squared μ).mean (fun w => matchesAt f g w.1 w.2 * matchesAt u v w.1 w.2) =
      ∑ j, Samples.corr μ μ (matchesAt f g) (fun x => u x j) (fun y => v y j) := by
  rw [Wick.squared_mean μ (fun x y => matchesAt f g x y * matchesAt u v x y),
    Weights.avg_rows]
  have he x y : matchesAt f g x y * matchesAt u v x y =
      ∑ j, u x j * v y j * matchesAt f g x y := by
    rw [mul_comm,← sum_mul]
    rfl
  simp only [he,mean_fin,Samples.corr]

lemma predict_product [DecidableEq W] (μ : Weights W) (z t : W → W)
    (f g : W → I → ℝ) (u v : W → J → ℝ) :
    (Wick.squared μ).mean (fun w =>
      matchesAt (estimates μ z f) (estimates μ t g) w.1 w.2 *
      matchesAt (estimates μ z u) (estimates μ t v) w.1 w.2) =
    (Wick.squared μ).mean (fun w =>
      matchesAt f g w.1 w.2 * matchesAt (estimates μ z u) (estimates μ t v) w.1 w.2) := by
  rw [product_count,product_count]
  exact sum_congr rfl fun j _ => (corr_first μ μ f g
    (project_known μ z (fun x => u x j)) (project_known μ t (fun y => v y j))).symm

end Subthree.Labels
