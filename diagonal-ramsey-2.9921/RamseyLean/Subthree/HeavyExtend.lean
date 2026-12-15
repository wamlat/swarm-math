import Subthree.HeavyEnergy

/-! An unconstrained extra slot multiplies the shared weight by the match count. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def extensions (S : Finset (Fin d → L)) (i : Fin (d+1)) :=
  univ.filter fun a => dropSlot a i ∈ S

omit [Fintype W] in
lemma shared_extensions (u : W → L → ℝ) (S : Finset (Fin d → L)) (i : Fin (d+1))
    (x y : W) :
    shared u (extensions S i) x y = shared u S x y * matchesAt u u x y := by
  unfold shared extensions matchesAt
  rw [sum_filter,slot_sum _ i,sum_mul]
  simp only [drop_put,slot_product,← ite_sum_zero]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

lemma squared_mean (μ : Weights W) {f g h : W → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (he : ∀ x, f x ^ 2 ≤ g x * h x) :
    μ.mean f ^ 2 ≤ μ.mean g * μ.mean h := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (μ.nonneg _) (hg _)
  · exact fun _ _ => mul_nonneg (μ.nonneg _) (hh _)
  intro x _
  rw [mul_pow,mul_mul_mul_comm (μ.mass x) (g x),← pow_two]
  exact mul_le_mul_of_nonneg_left (he x) (sq_nonneg _)

end Subthree.Labels
