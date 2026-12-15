import Subthree.LossDualColumn

/-! Resolve one masked score into the weighted sum of separate column tests. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

def columnPair (μ : Weights W) (f g : W → I → ℝ) (K : I → W → W → ℝ)
    (L : W → V → ℝ) (l : I) (y : V) :=
  perLabel μ (fun i q => f i q * L i y) (fun i q => g i q * L i y) K l

lemma hit_removed (μ : Weights W) (f g : W → I → ℝ) (K : I → W → W → ℝ)
    (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (a : I → Finset V) :
    onHits μ f g (fun l i j => K l i j * removed ν L r a l i j) =
      ∑ l, (∑ y ∈ a l, ν.mass y * columnPair μ f g K L l y) / r := by
  rw [onHits_fin]
  apply sum_congr rfl
  intro l _
  simp only [removed,masked,← mul_div_assoc]
  simp only [div_eq_mul_inv,Weights.mean_right,mul_sum,mean_fin]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [columnPair,perLabel,← Weights.mean_scale]
  congr 1
  funext w
  ring

end Subthree.Labels
