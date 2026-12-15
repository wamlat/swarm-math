import Subthree.LineMarginal

/-! Competing choices in the same message have small overlap whenever each one-coordinate average is small. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma pick_overlap (p : Weights A) {q r : Fin d → Fin t} (h : q ≠ r)
    (g : (Fin d → A) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hu : ∀ x i, (p.mean fun y => g (Function.update x i y)) ≤ C) :
    (batches d t p).mean (fun x => g (pick x q) * g (pick x r)) ≤
      (draws d p).mean g * C := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [refresh_cell p i (r i),← pick_marginal p q g,← Weights.mean_right]
  apply Weights.mean_mono
  intro x
  simp only [pick_other x q i hi,pick_same,Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (hu (pick x r) i) (hg _)

lemma capped_sum {f : A → ℝ} (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ 1) :
    (∑ i, f i) - ∑ i, f i * (∑ j ∈ univ.erase i, f j) ≤ min 1 (∑ i, f i) := by
  refine le_min ?_ (sub_le_self _ (sum_nonneg fun i _ =>
    mul_nonneg (h i) (sum_nonneg fun j _ => h j)))
  let S := ∑ i, f i
  have he : S*(S-1) ≤ ∑ i, f i * (∑ j ∈ univ.erase i, f j) := by
    unfold S
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h i)
    have hz := add_sum_erase univ f (mem_univ i)
    linarith [h' i]
  nlinarith [sq_nonneg (S-1)]

end Subthree.Labels
