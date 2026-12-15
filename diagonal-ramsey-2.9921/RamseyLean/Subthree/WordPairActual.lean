import Subthree.WordPairPrediction

/-! The restricted word average counts second matches allowed by the relation at each first match. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L I J : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype J]
  {μ : Weights W} {u v : W → L → ℝ} {G : L → L → Prop}
  {a : I → L} {b : J → L}

def permittedCount (G : L → L → Prop) (a : I → L) (b : J → L)
    (u v : W → L → ℝ) (l : I) (x y : W) :=
  ∑ r, if G (a l) (b r) then u x (b r) * v y (b r) else 0

lemma word_observed (μ : Weights W) (hg : ∀ l r, G l r → G r l)
    (ha : Function.Injective a) (hb : Function.Injective b) (u v : W → L → ℝ) :
    Samples.corr μ μ (selectCount u v (choices G (twoSets a b)))
      (fun _ => 1) (fun _ => 1) =
      onHits μ (fun x l => u x (a l)) (fun y l => v y (a l)) (permittedCount G a b u v) := by
  rw [corr_ones]
  simp only [two_entry hg ha hb,onHits,permittedCount]

end Subthree.Labels
