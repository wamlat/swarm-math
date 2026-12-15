import Subthree.LoebRareSquare

/-! If two bounded arrays agree on all matched positions away from an exceptional row event, their difference in mean square is controlled by the match count there. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma clipped_dist {x y c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) :
    (x-y)^2 ≤ (2*c)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans ((add_le_add hx hy).trans_eq (two_mul c).symm)) 2

lemma hit_exceptional (μ : Weights W) (hf : Bits f) (hg : Bits g) (e : W × W → ℝ)
    (hx : ∀ l i j, |K l i j| ≤ C) (hy : ∀ l i j, |H l i j| ≤ C)
    (he : ∀ w, e w = 1 ∨ (e w = 0 ∧ ∀ l ∈ matchSet f g w, K l w.1 w.2 = H l w.1 w.2)) :
    onHits μ f g (fun l i j => (K l i j - H l i j)^2) ≤
      (2*C)^2 * (Wick.squared μ).mean (fun w => e w * matchesAt f g w.1 w.2) := by
  rw [onHits_binary μ hf hg,← Weights.mean_scale]
  apply Weights.mean_mono
  intro w
  rcases he w with hw|⟨hw,h⟩
  · rw [hw,one_mul,hf.total_count hg w]
    apply (sum_le_sum (s := matchSet f g w) (fun l _ =>
      clipped_dist (hx l w.1 w.2) (hy l w.1 w.2))).trans_eq
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [hw,zero_mul,mul_zero]
  exact le_of_eq (sum_eq_zero fun _ hl => by rw [h _ hl,sub_self,zero_pow (by decide : 2 ≠ 0)])

end Subthree.Labels
