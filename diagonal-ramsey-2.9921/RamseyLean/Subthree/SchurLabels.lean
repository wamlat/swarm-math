import Subthree.SparseApprox

/-! Schur's test for the sparse matrices. This supplies the uniform
operator bound needed for the prediction residual in the projection
argument. No dependence on the number of labels occurs in the bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

def applyMatrix (R : L → L → ℝ) (v : L → ℝ) (i : L) := ∑ j, R i j * v j

lemma schur_row {R : L → L → ℝ} {H : ℝ} (hn : ∀ i j, 0 ≤ R i j)
    (hr : ∀ i, ∑ j, R i j ≤ H) (i : L) (v : L → ℝ) :
    (applyMatrix R v i)^2 ≤ H * ∑ j, R i j * (v j)^2 := by
  have hp (j : L) := mul_nonneg (hn i j) (sq_nonneg (v j))
  apply le_trans _ (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun j _ => hp j))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun j _ => hn i j
  · exact fun j _ => hp j
  intro j _
  exact le_of_eq (by ring)

theorem Sparse.schur {R : L → L → ℝ} {H δ : ℝ} (h : Sparse R δ H C) (hp : 0 ≤ H)
    (v : L → ℝ) : ∑ i, (applyMatrix R v i)^2 ≤ H^2 * ∑ j, (v j)^2 := by
  apply (sum_le_sum fun i _ => schur_row (fun i j => (h.entries i j).1) h.rows i v).trans
  rw [← mul_sum,sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.cols j) (sq_nonneg _)

def Op (R : L → L → ℝ) (H : ℝ) :=
  ∀ v : L → ℝ, ∑ i, (applyMatrix R v i)^2 ≤ H^2 * ∑ j, (v j)^2

theorem gram_cut (k : ℕ) (C : ℝ) (hc : 0 < C) {b : ℕ → ℝ} (hb : Rates.Slow b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧
      ∀ᶠ n : ℕ in atTop, ∀ {W L : Type} [Fintype W] [DecidableEq W] [Fintype L]
        [DecidableEq L] {μ : Weights W} {f : W → L → ℝ} {r : W → W},
        Family μ f n k C → size r ≤ b n →
        ∃ (z : W → W) (R : L → L → ℝ), Accurate μ f n k C (Rates.penalty n) r z ∧ Op R H ∧
          sumSq (fun l q => joint μ n (residual μ z f) (residual μ z f) l q - R l q) /
            (n:ℝ)^2 < ε := by
  obtain ⟨δ,hd,hu,h⟩ := fixed_accuracy k C hb he
  have hp := mul_pos (rates hc hc).2.2.2.2 (zero_lt_one.trans_le (one_ell hd hu))
  refine ⟨_,hp,?_⟩
  filter_upwards [h] with n hn
  intro W L fw dw fl dl μ f r hf hr
  obtain ⟨z,hz⟩ := observation hf (Rates.penalty_pos n) r
  obtain ⟨R,hR,he⟩ := hn hf hz hr
  exact ⟨z,R,hz,hR.schur hp.le,he⟩

end Mixed
end Subthree
