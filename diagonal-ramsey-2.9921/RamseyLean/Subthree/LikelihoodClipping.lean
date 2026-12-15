import Subthree.RunLikelihoodMoments

/-! Bound the squared error of clipping above a second cutoff by a bounded function and a fourth moment. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {M D z : ℝ} {φ : ℝ → ℝ}

def clipped (M z : ℝ) := max 0 (min z M)

def cappedError (M D z : ℝ) := min ((clipped M z - z)^2) D

lemma clipped_mem (hM : 0 ≤ M) (z : ℝ) : clipped M z ∈ Set.Icc (0:ℝ) M :=
  ⟨le_max_left _ _,max_le hM (min_le_right _ _)⟩

lemma clipped_dist (hM : 0 ≤ M) (z : ℝ) : (clipped M z - z)^2 ≤ z^2 := by
  rcases le_total 0 z with hz|hz
  · have h₁ : clipped M z ≤ z := max_le hz (min_le_left _ _)
    have h₂ := (clipped_mem hM z).1
    nlinarith [mul_nonneg h₂ (sub_nonneg.mpr h₁)]
  rw [clipped,max_eq_left ((min_le_left z M).trans hz),zero_sub,neg_sq]

lemma cappedError_le (M D z : ℝ) : cappedError M D z ≤ (clipped M z - z)^2 :=
  min_le_left _ _

lemma clipping_tail (hM : 0 ≤ M) (hD : 0 < D) (z : ℝ) :
    (clipped M z - z)^2 ≤ cappedError M D z + D⁻¹ * z^4 := by
  unfold cappedError
  rcases le_total ((clipped M z-z)^2) D with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h,← div_eq_inv_mul]
  have ht := clipped_dist hM z
  apply ht.trans
  apply le_add_of_nonneg_of_le hD.le
  rw [le_div_iff₀ hD]
  exact (mul_le_mul_of_nonneg_left (h.trans ht) (sq_nonneg _)).trans_eq (by ring)

end Chaos

end Subthree.Frob.Residual.Retain
