import Subthree.RunMarkContrast

/-! The error against a uniformly bounded position test is controlled by the second moment of the number of matches. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

def testSum (f g : W → I → ℝ) (K : I → W → W → ℝ) (w : W × W) :=
  ∑ l, f w.1 l * g w.2 l * K l w.1 w.2

omit [Fintype W] in
lemma test_sum_bound (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    (hk : ∀ l i j, |K l i j| ≤ B) (w : W × W) :
    |testSum f g K w| ≤ B * matchesAt f g w.1 w.2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_comm,matchesAt,sum_mul]
  refine sum_le_sum fun l _ => ?_
  have h := mul_nonneg (hf w.1 l) (hg w.2 l)
  rw [abs_mul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hk l _ _) h

lemma onHits_cs (μ : Weights W) (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    (hk : ∀ l i j, |K l i j| ≤ B) (X : W × W → ℝ) :
    onHits μ f g (fun l i j => X (i,j) * K l i j) ^ 2 ≤
      (Wick.squared μ).mean (fun w => X w ^ 2) *
        (B^2 * (Wick.squared μ).mean (fun w => matchesAt f g w.1 w.2 ^ 2)) := by
  have he (w : W × W) : (∑ l, f w.1 l * g w.2 l * (X w * K l w.1 w.2)) =
      X w * testSum f g K w := by
    simp only [testSum,mul_sum,mul_left_comm (f _ _ * g _ _) (X _)]
  unfold onHits
  simp_rw [he]
  apply (Variation.cs _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Weights.mean_nonneg _ fun _ => sq_nonneg _)
  rw [← Weights.mean_scale]
  apply Weights.mean_mono
  intro w
  rw [← mul_pow,← sq_abs (testSum _ _ _ _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (test_sum_bound hf hg hk w) 2

end Subthree.Labels
