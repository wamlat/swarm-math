import Subthree.SampleShift

/-! A finite estimate of the pairing with any bounded test. It requires the squared length bound on the second list alone. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def bulk (k m t : ℕ) (C D B x : ℝ) :=
  √((1+k) * fee C * ((1+k)*(B^2/t) + biasFee m D x))

def bill (k m t : ℕ) (C D B x b : ℝ) :=
  D * (bulk k m t C D B x + C*B*(t*b) + √((k:ℝ)^2 * √x))

theorem bound (hf : Family μ u n k C) (hv : Family ν v n m D)
    {b : ℝ} (hb : ν.mean (fun y => squareLength (v y)) ≤ b)
    (hT : ∀ x y, |T x y| ≤ B) (hB : 0 ≤ B) (ht : 0 < t) (hm : 0 < M) (hn : M^t ≤ n) :
    |dot μ ν u v T| ≤ bill k m t C D B (box μ ν T) (lengthFee m D b / M) := by
  have hg : |truncated μ u n t (columns hv) T| ≤ bulk k m t C D B (box μ ν T) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    apply (truncated_bound hf _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (fee_nn C))
    exact (testing_bound hf _ hT ht).trans (add_le_add_right (bias_control μ hv T) _)
  have hl := missing_bound hf (columns hv) hT hB ht hm hn
  rw [dot_eq μ u hv,← remainder_eq μ u hv.power (columns hv) T ht,
    abs_mul,abs_of_pos hv.constant,bill]
  apply mul_le_mul_of_nonneg_left _ hv.constant.le
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add hg (hl.trans ?_))) (adjust_bound hf hv T)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (length_bound hv hb) hm.le) (Nat.cast_nonneg _))
    (mul_nonneg hf.constant.le hB)

end Subthree.Labels.Samples
