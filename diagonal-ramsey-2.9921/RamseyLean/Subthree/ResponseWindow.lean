import Subthree.ResponseFamily

/-! Keep responses above δ and cap them at M. Division by M then
gives a fractional list, with no further discretization. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}

variable {δ M : ℝ}

def window (δ M x : ℝ) := if δ < x then min x M else 0

def output (δ M : ℝ) (q : V → I → ℝ) (y : V) (l : I) := window δ M (q y l)/M

lemma window_nn (hδ : 0 < δ) (hM : 0 < M) (x : ℝ) : 0 ≤ window δ M x := by
  unfold window
  split
  next h => exact le_min (hδ.trans h).le hM.le
  exact le_rfl

lemma window_le (hM : 0 < M) (δ x : ℝ) : window δ M x / M ≤ 1 := by
  rw [div_le_one hM]
  unfold window
  split
  · exact min_le_right _ _
  exact hM.le

lemma window_bound (hδ : 0 < δ) (hM : 0 < M) (x : ℝ) :
    window δ M x / M ≤ (δ^2)⁻¹*x^2 := by
  by_cases h : δ < x
  · apply (window_le hM δ x).trans
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hδ.le h.le _
  simp only [window,h,ite_false,zero_div]
  positivity

lemma window_error (hδ : 0 < δ) {x : ℝ} (hx : x ≤ M) (y : ℝ) :
    (x-window δ M y)^2 ≤ (if x ≤ 2*δ then x^2 else 0) + 4*(x-y)^2 := by
  have he : 0 ≤ if x ≤ 2*δ then x^2 else 0 := by split <;> positivity
  unfold window
  split
  · apply le_add_of_nonneg_of_le he
    rcases le_total y M with h|h
    · rw [min_eq_left h]
      linarith only [sq_nonneg (x-y)]
    rw [min_eq_right h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
      sq_nonneg (x-y),sq_nonneg (y-M)]
  next hy =>
    rw [sub_zero]
    split
    · exact le_add_of_nonneg_right (by positivity)
    next h =>
      have hp : 0 < x := by linarith
      rw [zero_add,← show (2:ℝ)^2 = 4 by norm_num,← mul_pow]
      exact pow_le_pow_left₀ hp.le (by linarith) _

end Subthree.Frob
