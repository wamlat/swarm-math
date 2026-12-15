import Subthree.WordMoments

/-! Conditioning on cells containing the tested events preserves the count integral exactly. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma corr_count (μ : Weights W) (ν : Weights V) (u : W → L → ℝ) (v : V → L → ℝ)
    (f : W → ℝ) (g : V → ℝ) :
    Samples.corr μ ν (matchesAt u v) f g =
      ∑ l, μ.mean (fun x => f x * u x l) * ν.mean (fun y => g y * v y l) := by
  simp only [Samples.corr,matchesAt,mul_sum,mean_fin]
  exact sum_congr rfl fun l _ => by
    simp only [mul_mul_mul_comm (f _) (g _) (u _ l) (v _ l),
      Weights.mean_scale,Weights.mean_right]

lemma corr_first [DecidableEq W] [DecidableEq V] (μ : Weights W) (ν : Weights V)
    (u : W → L → ℝ) (v : V → L → ℝ) {z : W → W} {r : V → V}
    {f : W → ℝ} {g : V → ℝ} (hz : Known z f) (hr : Known r g) :
    Samples.corr μ ν (matchesAt u v) f g = Samples.corr μ ν
      (matchesAt (estimates μ z u) (estimates ν r v)) f g := by
  rw [corr_count,corr_count]
  apply sum_congr rfl
  intro l _
  rw [← hz.test μ (fun x => u x l),← hr.test ν (fun y => v y l)]
  rfl

end Subthree.Labels
