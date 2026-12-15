import Subthree.LossNested

/-! A weighted sum over positions on two independently drawn rows. Indicator weights count each matched position once. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

def onHits (μ : Weights W) (f g : W → I → ℝ) (K : I → W → W → ℝ) :=
  (Wick.squared μ).mean (fun w => ∑ l, f w.1 l * g w.2 l * K l w.1 w.2)

lemma onHits_fin (μ : Weights W) (f g : W → I → ℝ) (K : I → W → W → ℝ) :
    onHits μ f g K =
      ∑ l, (Wick.squared μ).mean (fun w => f w.1 l * g w.2 l * K l w.1 w.2) :=
  mean_fin _ _ _

lemma onHits_plain (μ : Weights W) (f g : W → I → ℝ) (K : W → W → ℝ) :
    onHits μ f g (fun _ => K) =
      (Wick.squared μ).mean (fun w => matchesAt f g w.1 w.2 * K w.1 w.2) := by
  simp only [onHits,matchesAt,sum_mul]

lemma onHits_sub (μ : Weights W) (f g : W → I → ℝ) (K H : I → W → W → ℝ) :
    onHits μ f g (fun l i j => K l i j - H l i j) = onHits μ f g K - onHits μ f g H := by
  simp only [onHits,mul_sub,sum_sub_distrib,Weights.mean_sub]

lemma onHits_add (μ : Weights W) (f g : W → I → ℝ) (K H : I → W → W → ℝ) :
    onHits μ f g (fun l i j => K l i j + H l i j) = onHits μ f g K + onHits μ f g H := by
  simp only [onHits,mul_add,sum_add_distrib,Weights.mean_add]

lemma onHits_scale (μ : Weights W) (f g : W → I → ℝ) (K : I → W → W → ℝ) (t : ℝ) :
    onHits μ f g (fun l i j => t * K l i j) = t * onHits μ f g K := by
  simp only [onHits,mul_left_comm (f _ _ * g _ _) t,← mul_sum,Weights.mean_scale]

lemma onHits_nonneg {K : I → W → W → ℝ} (μ : Weights W)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (ht : ∀ l i j, 0 ≤ K l i j) :
    0 ≤ onHits μ f g K :=
  Weights.mean_nonneg _ fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (hf _ _) (hg _ _)) (ht _ _ _)

end Subthree.Labels
