import Subthree.WordPredictedProduct

/-! The predicted unrestricted word average is the predicted second count summed over actual first matches. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L I J : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype J]
  {μ : Weights W} {u v : W → L → ℝ} {G : L → L → Prop}
  {a : I → L} {b : J → L}

lemma corr_ones (μ : Weights W) (K : W → W → ℝ) :
    Samples.corr μ μ K (fun _ => 1) (fun _ => 1) =
      (Wick.squared μ).mean (fun w => K w.1 w.2) := by
  rw [Wick.squared_mean μ K,Weights.avg_rows]
  simp only [Samples.corr,one_mul]

lemma word_forecasts [DecidableEq W] (μ : Weights W) (z t : W → W)
    (ha : Function.Injective a) (hb : Function.Injective b) (u v : W → L → ℝ) :
    Samples.corr μ μ (selectCount (estimates μ z u) (estimates μ t v)
      (selected (twoSets a b))) (fun _ => 1) (fun _ => 1) =
      onHits μ (fun x l => u x (a l)) (fun y l => v y (a l)) (fun _ =>
        matchesAt (estimates μ z (fun x r => u x (b r)))
          (estimates μ t (fun y r => v y (b r)))) := by
  rw [corr_ones,onHits_plain]
  simp only [two_full ha hb]
  exact predict_product μ z t (fun x l => u x (a l)) (fun y l => v y (a l))
    (fun x r => u x (b r)) (fun y r => v y (b r))

end Subthree.Labels
