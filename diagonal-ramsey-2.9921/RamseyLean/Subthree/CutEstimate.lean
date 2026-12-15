import Subthree.OverlapMoments

/-! Uniform rectangle and covariance estimates. Set indicators may vary
with the graph, as may the multipliers used on each side. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology

namespace Weighted
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {μ : Weights W} {ν : Weights V} {ρ : Weights U}
  {L : W → V → ℝ} {M : V → U → ℝ} {b d s : ℝ}

variable {n k a A : ℝ} {X : W → W → ℝ}

lemma energy_bound {f : W → ℝ} {r : ℝ} (μ : Weights W) (hf : ∀ i, |f i| ≤ r) :
    energy μ f ≤ r^2 := by
  apply μ.mean_le
  intro i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

theorem Op.pair (h : Op μ ν L b) (f : W → ℝ) (g : V → ℝ) :
    (μ.mean (fun i => f i * action ν L g i))^2 ≤ energy μ f * (b * energy ν g) :=
  (Variation.cs μ _ _).trans (mul_le_mul_of_nonneg_left (h g) (energy_nn _ _))

theorem Op.cut (h : Op μ ν L (b^2)) (hb : 0 ≤ b) {f : W → ℝ} {g : V → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |μ.mean (fun i => f i * action ν L g i)| ≤ b := by
  apply le_of_sq_le_sq _ hb
  rw [sq_abs]
  apply (h.pair f g).trans
  apply (mul_le_mul (energy_bound μ hf) (mul_le_mul_of_nonneg_left (energy_bound ν hg)
    (sq_nonneg b)) (mul_nonneg (sq_nonneg b) (energy_nn _ _)) (by norm_num)).trans
  simp

theorem Control.rectangle (h : Control μ X n b k a A) (hn : 0 < n) (hb : 0 < b)
    {f g : W → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |μ.avg (fun i y => f i * X i y * g y)| ≤ b/n := by
  simp only [Weights.avg_rows,mul_assoc,Weights.mean_scale]
  exact h.norm.cut (div_pos hb hn).le hf hg

theorem Control.total (h : Control μ X n b k a A) (hn : 0 < n) (hb : 0 < b) :
    0 ≤ μ.avg X ∧ μ.avg X ≤ b/n := by
  have hl := h.pos (fun _ => 1)
  have hu := h.rectangle hn hb (f := fun _ => 1) (g := fun _ => 1)
    (by simp) (by simp)
  simpa only [action,Weights.avg_rows,one_mul,mul_one] using And.intro hl (le_trans
    (le_abs_self _) hu)

theorem mixed_square {Y : W → W → ℝ} (h : Op μ μ X b) :
    μ.avg (fun i j => (comp μ X (flip Y) i j)^2) ≤ b * μ.avg (fun i j => (Y i j)^2) := by
  rw [Weights.avg_columns,Weights.avg_rows μ (fun i j => (Y i j)^2),← Weights.mean_scale]
  exact μ.mean_mono fun j => h (Y j)

theorem Control.four_cycle (h : Control μ X n b k a A) (ha : 0 < a/k) :
    μ.avg (fun i j => (μ.mean (fun y => X i y * X j y))^2) ≤
      (b/n)^2 * momentBound (a/k) A 2 :=
  (mixed_square (Y := X) h.norm).trans
    (mul_le_mul_of_nonneg_left (h.tail.second ha) (sq_nonneg _))

end Weighted
end Subthree
