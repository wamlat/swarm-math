import Subthree.WitnessCore

/-! Discarding large positive means costs O(1 / n) uniformly over the column multiplier. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

lemma Cap.tail (hd : Cap ν d n C a) (hn : 0 < n) (ht : (a + log (n^2))*C ≤ n*t)
    (hb : 0 ≤ b) (h : ∀ y, d y ≤ t → g y ≤ 0) (hg : ∀ y, g y ≤ b*n) :
    ν.mean g ≤ b/n := by
  have hv (y : V) : g y ≤ b/n * excess n C a d y := by
    rcases le_or_gt (d y) t with hy|hy
    · exact (h y hy).trans (mul_nonneg (by positivity) (exp_pos _).le)
    have he := large_excess hn hd.pos ((le_div_iff₀ hd.pos).mpr ht) hy
    apply (hg y).trans
    rw [show b*n = b/n * n^2 by field_simp]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  apply (ν.mean_mono hv).trans
  rw [Weights.mean_scale]
  exact mul_le_of_le_one_right (by positivity) hd.unit

lemma capped_score (hd : Cap ν d n C a) (hn : 0 < n) (ht : (a + log (n^2))*C ≤ n*t)
    (hb : 0 ≤ b) (hl : ∀ i y, |L i y| ≤ b*n) (hx : ∀ i y, |X i y| ≤ K)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) :
    score σ ν L f (fun y => if d y ≤ t then g y else 0) X - score σ ν L f g X ≤
      (b*K^2)/n := by
  rw [score,score,← Weights.mean_sub]
  apply hd.tail hn ht (by positivity)
  · intro y hy
    simp [hy]
  intro y
  split
  · rw [sub_self]; positivity
  rw [zero_mul,zero_sub]
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_of_nonneg (hg y).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hg y).2).trans
  apply (Pivot.mean_abs _ _).trans
  apply σ.mean_le
  intro i
  rw [abs_mul,abs_of_nonneg (hf i).1,abs_mul,abs_of_nonneg (sq_nonneg (X i y))]
  apply (mul_le_of_le_one_left (by positivity) (hf i).2).trans
  rw [mul_right_comm b]
  exact mul_le_mul (hl i y) (sq_le_sq.mpr ((hx i y).trans (le_abs_self _)))
    (sq_nonneg _) (by positivity)


end Bulk

end Subthree
