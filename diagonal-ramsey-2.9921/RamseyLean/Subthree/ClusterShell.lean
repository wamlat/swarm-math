import Subthree.ClusterZone

/-! When a link is lost both joint frequencies are at most the upper cutoff. Their product is bounded by the shell energy on the larger side. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

lemma shell_pos (ω δ x : ℝ) : 0 ≤ shell ω δ x := by
  unfold shell
  split <;> positivity

lemma shell_max {ω δ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : ω ≤ max x y) (h₂ : max x y ≤ δ) :
    x * y ≤ shell ω δ x + shell ω δ y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h] at h₁ h₂
    apply le_add_of_nonneg_of_le (shell_pos _ _ _)
    rw [shell,ite_eq_left ⟨h₁,h₂⟩,sq]
    exact mul_le_mul_of_nonneg_right h hy
  rw [max_eq_left h] at h₁ h₂
  apply le_add_of_le_of_nonneg _ (shell_pos _ _ _)
  rw [shell,ite_eq_left ⟨h₁,h₂⟩,sq]
  exact mul_le_mul_of_nonneg_left h hx

def thinEnergy (k : ℕ) (C δ : ℝ) := 6 * jointCost k C C * δ * ell δ

lemma Family.thin [DecidableEq L] (hf : Family μ u n k C)
    (hc : cutoff C C n ≤ pairLevel n) (hl : pairLevel n ≤ radius r) :
    medium (joint μ n u u) (pairLevel n) (radius r) / (n:ℝ)^2 ≤ thinEnergy k C (radius r) :=
  hf.intermediate hf ((cutoff_pos hf.constant hf.constant hf.power).trans_le hc)
    ((cost_lt hf.constant hf.constant hf.power).trans_le
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))) hl (radius_le r)

end Subthree.Labels
