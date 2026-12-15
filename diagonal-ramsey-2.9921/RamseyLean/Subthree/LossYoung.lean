import Subthree.LossPattern

/-! A scaled sum-of-squares bound controls the effect of replacing a test by an approximation. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma scaled_products (x y : ℝ) {δ : ℝ} (hd : 0 < δ) :
    |x*y| ≤ δ*x^2 + δ⁻¹*y^2 := by
  rw [inv_mul_eq_div]
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne',abs_mul]
  nlinarith only [sq_nonneg (δ*|x| - |y|),sq_abs (δ*x),sq_abs y,
    mul_nonneg (sq_nonneg δ) (sq_nonneg x),sq_nonneg y,
    show δ^2*|x|^2 = δ^2*x^2 by rw [sq_abs]]

lemma onHits_abs (μ : Weights W) (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    (K : I → W → W → ℝ) :
    |onHits μ f g K| ≤ onHits μ f g (fun l i j => |K l i j|) := by
  apply (Residual.Pivot.mean_abs _ _).trans
  apply Weights.mean_mono
  intro w
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun _ _ => by rw [abs_mul,abs_of_nonneg (mul_nonneg (hf _ _) (hg _ _))]

lemma onHits_young (μ : Weights W) (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    (K H : I → W → W → ℝ) (hd : 0 < δ) :
    |onHits μ f g (fun l i j => K l i j * H l i j)| ≤
      δ*onHits μ f g (fun l i j => K l i j ^ 2) +
      δ⁻¹*onHits μ f g (fun l i j => H l i j ^ 2) := by
  rw [← onHits_scale,← onHits_scale,← onHits_add]
  exact (onHits_abs μ hf hg _).trans (onHits_mono μ hf hg (fun _ _ _ => scaled_products _ _ hd))

end Subthree.Labels
