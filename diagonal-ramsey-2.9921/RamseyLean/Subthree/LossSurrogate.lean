import Subthree.LossIntersection

/-! For approximated column responses a missed large value is controlled by its squared approximation error. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

def highBit (δ x : ℝ) := if δ/2 < x then (1:ℝ) else 0

lemma highBit_nn (δ x : ℝ) : 0 ≤ highBit δ x := by unfold highBit; split <;> simp

lemma highBit_le (δ x : ℝ) : highBit δ x ≤ 1 := by unfold highBit; split <;> simp

def surcharge (δ : ℝ) := ((δ/2)^2)⁻¹

lemma surcharge_nn (δ : ℝ) : 0 ≤ surcharge δ := by unfold surcharge; positivity

lemma surcharge_one (hd : 0 < δ) {x : ℝ} (hx : δ/2 ≤ x) :
    1 ≤ surcharge δ * x^2 := by
  rw [surcharge,le_inv_mul_iff₀ (by positivity),mul_one]
  exact pow_le_pow_left₀ (half_pos hd).le hx _

lemma highBit_cost (hd : 0 < δ) (x : ℝ) :
    highBit δ x ≤ surcharge δ * x^2 := by
  unfold highBit
  split
  next h => exact surcharge_one hd h.le
  exact mul_nonneg (surcharge_nn _) (sq_nonneg _)

lemma highBit_pair (hd : 0 < δ) {x y : ℝ} (hx : δ < x) (hy : δ < y) (z t : ℝ) :
    1 ≤ highBit δ z * highBit δ t +
      surcharge δ * (x-z)^2 + surcharge δ * (y-t)^2 := by
  have hn := mul_nonneg (highBit_nn δ z) (highBit_nn δ t)
  have hu := mul_nonneg (surcharge_nn δ) (sq_nonneg (x-z))
  have hv := mul_nonneg (surcharge_nn δ) (sq_nonneg (y-t))
  by_cases hz : δ/2 < z
  · by_cases ht : δ/2 < t
    · rw [highBit,highBit,ite_eq_left hz,ite_eq_left ht,one_mul]
      exact le_trans (le_add_of_nonneg_right hu) (le_add_of_nonneg_right hv)
    exact le_add_of_nonneg_of_le (add_nonneg hn hu) (surcharge_one hd (by linarith))
  exact le_trans (le_add_of_nonneg_of_le hn (surcharge_one hd (by linarith)))
    (le_add_of_nonneg_right hv)

end Subthree.Labels
