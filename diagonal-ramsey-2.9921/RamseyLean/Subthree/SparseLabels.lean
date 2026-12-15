import Subthree.ObservationLemma

/-! The squared mass of the prediction matrix on a symmetric sparse
set is controlled by its trace. This holds even when the positions
come from another list. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

variable [Fintype I] {M T : I → I → ℝ}

def diagonal (M : I → I → ℝ) := ∑ l, M l l

def onSet (M : I → I → ℝ) (δ : ℝ) (F : I → I → ℝ) :=
  ∑ l, ∑ q, if δ ≤ M l q then F l q else 0

def exposed (M T : I → I → ℝ) (δ : ℝ) :=
  onSet M δ (fun l q => (T l q)^2)

lemma onSet_swap (hm : ∀ l q, M l q = M q l) (δ : ℝ) (F : I → I → ℝ) :
    onSet M δ (fun l q => F q l) = onSet M δ F := by
  unfold onSet
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro q _
  rw [hm q l]

omit [Fintype I] in
lemma self_joint (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (l q : I) :
    2*joint μ n f f l q ≤ joint μ n f f l l + joint μ n f f q q := by
  unfold joint
  rw [mul_left_comm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Weights.mean_add,← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  nlinarith only [sq_nonneg (f i l - f i q)]

lemma trace_eq (μ : Weights W) (n : ℕ) (f : W → I → ℝ) :
    diagonal (joint μ n f f) = n*μ.mean (fun i => Observe.squareLength (f i)) := by
  simp only [diagonal,joint,Observe.squareLength,pow_two,mean_fin,mul_sum]

lemma weighted_row (hf : Family μ f n k C) {δ : ℝ} (hs : ∀ l, (high (M l) δ).card ≤ n) :
    let T := joint μ n f f
    onSet M δ (fun l q => T l l * T l q) ≤ shortCost n C C * diagonal T := by
  intro T
  rw [onSet,diagonal,mul_sum]
  apply sum_le_sum
  intro l _
  have he : ∑ q, (if δ ≤ M l q then T l l * T l q else 0) =
      T l l * ∑ q ∈ high (M l) δ, T l q := by
    rw [high,← sum_filter,mul_sum]
  rw [he,mul_comm (shortCost _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf.row_cost hf l (hs l)) (hf.joint_bound hf l l).1

theorem Family.sparse (hf : Family μ f n k C) {δ : ℝ} (hm : ∀ l q, M l q = M q l)
    (hs : ∀ l, (high (M l) δ).card ≤ n) :
    exposed M (joint μ n f f) δ ≤ shortCost n C C * diagonal (joint μ n f f) := by
  let T := joint μ n f f
  let F := fun l q => T l l * T l q
  have hh : 2*exposed M T δ ≤ onSet M δ F + onSet M δ (fun l q => F q l) := by
    simp only [exposed,onSet,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro l _
    apply sum_le_sum
    intro q _
    split
    · unfold F T
      rw [joint_swap μ n f f q l]
      nlinarith only [mul_le_mul_of_nonneg_right (self_joint μ n f l q)
        (hf.joint_bound hf l q).1]
    norm_num
  rw [onSet_swap hm δ F] at hh
  have he : onSet M δ F ≤ shortCost n C C * diagonal T := weighted_row hf hs
  change exposed M T δ ≤ shortCost n C C * diagonal T
  linarith only [hh,he]

end Labels
end Subthree
