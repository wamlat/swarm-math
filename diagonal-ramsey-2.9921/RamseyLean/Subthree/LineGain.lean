import Subthree.LineAverage

/-! The expected hit count for a fixed row controls the entire weighted sum of its products. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

def hits (u : W → L → ℝ) (w : (Fin (d+1) → L) → ℝ) (x : W)
    (y : Fin d → Fin t → Option L) := ∑ l, forecast w y l * u x l

lemma Lines.gain (h : Lines w) (hf : Family μ u n k C) (x : W) (ht : 2*t^d ≤ n) :
    ((↑t:ℝ)^d / (2*capacity n k ^ d)) *
        (∑ b, monomial u b x * w b) ≤
      (batches d t (readLabel hf x)).mean (hits u w x) := by
  have hc := capacity_pos hf
  have hv : (↑t:ℝ)^d * (1 / capacity n k) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ hc (by norm_num),one_mul,mul_comm]
    unfold capacity
    exact_mod_cast (ht.trans (Nat.le_mul_of_pos_left n hf.width))
  unfold hits
  rw [Coupling.mean_sum _ _ (fun l y => forecast w y l * u x l),
    sum_tuples,sum_comm,mul_sum]
  apply sum_le_sum
  intro l _
  have hu (a : Fin d → Option L) : prediction w l a ≤ 1 :=
    (single_le_sum (f := fun z => prediction w z a)
      (fun z _ => h.prediction_pos z a) (mem_univ l)).trans (h.prediction_sum a)
  have hl := pick_yield _ _ (h.prediction_pos l) hu (h.input_mean hf x l)
    (by positivity) hv
  rw [prediction_mean] at hl
  rw [Weights.mean_right]
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (hf.nonneg x l))
  apply le_of_eq
  simp only [monomial,prod_cons (u x),mul_sum,sum_div,sum_mul]
  exact sum_congr rfl fun b _ => by ring

end Subthree.Labels
