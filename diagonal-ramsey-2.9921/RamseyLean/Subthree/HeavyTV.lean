import Subthree.HeavyError

/-! Only the separated words enter the squared total variation error. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable [DecidableEq W] {z : W → W}

def tvSquare (μ : Weights W) (z : W → W) (u : W → L → ℝ) (n d : ℕ) :=
  ∑ a ∈ univ.filter (separated (d := d) μ u n), μ.mean (discrepancy μ z u a) ^ 2

lemma tvSquare_pos (μ : Weights W) (z : W → W) (u : W → L → ℝ) (n d : ℕ) :
    0 ≤ tvSquare μ z u n d := sum_nonneg fun _ _ => sq_nonneg _

theorem Family.tv_bound (hf : Family μ u n k C) (z : W → W) (d : ℕ) :
    let v := estimates μ z u
    tvSquare μ z u n d ≤ 2 * barrier n d * totalError μ z u d +
      4 * (massOf μ u (large μ u n d (apart μ u n)) +
        massOf μ v (large μ v n d (fun _ _ => True))) := by
  intro v
  have hp := (barrier_pos hf.power d).le
  simp only [tvSquare,massOf,large,sum_filter,totalError,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have he : 0 ≤ μ.mean (discrepancy μ z u a) := μ.mean_nonneg fun _ => abs_nonneg _
  have ht : fits (fun _ _ => True) a := fun _ _ _ => trivial
  by_cases ha : separated μ u n a
  · rw [ite_eq_left ha]
    unfold separated at ha
    simp only [ha,ht,true_and]
    exact square_split he hp (hf.error_le z a)
  rw [ite_eq_right ha]
  split_ifs <;> positivity

end Subthree.Labels
