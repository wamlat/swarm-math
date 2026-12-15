import Subthree.WordTests

/-! Each error on a row event is bounded by the conditional mean absolute error, including words of length one. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma Family.tested_le (hf : Family μ u n k C) {f : W → ℝ} (h : ∀ x, |f x| ≤ 1)
    (a : Fin d → L) : |tested μ u f a| ≤ frequency μ u a := by
  apply (absolute _ _).trans
  apply μ.mean_mono
  intro x
  rw [abs_mul,abs_of_nonneg (hf.product_range a x).1]
  exact mul_le_of_le_one_left (hf.product_range a x).1 (h x)

variable [DecidableEq W]

omit [Fintype L] in
lemma tested_gap {z : W → W} {f : W → ℝ} (μ : Weights W) (u : W → L → ℝ)
    (hz : Known z f) (hf : ∀ x, |f x| ≤ 1) (a : Fin d → L) :
    |tested μ u f a - tested μ (estimates μ z u) f a| ≤ μ.mean (discrepancy μ z u a) := by
  rw [tested,tested,← hz.test μ (monomial u a),← Weights.mean_sub]
  apply (absolute _ _).trans
  apply μ.mean_mono
  intro x
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf _)

lemma tvSquare_single (μ : Weights W) (z : W → W) (u : W → L → ℝ) (hd : d < 2) :
    tvSquare μ z u n d = 0 := by
  have he (a : Fin d → L) : discrepancy μ z u a = fun _ => 0 := by
    funext x
    unfold discrepancy monomial
    interval_cases d <;> simp [estimates,Observe.project,Weights.mean_const]
  simp [tvSquare,he,Weights.mean_const]

omit [Fintype W] [DecidableEq W] in
lemma omitted_single (G : L → L → Prop) (hd : d < 2) : omitted G d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  apply (mem_filter.mp ha).2
  intro i j h
  exact False.elim (h (by omega))

end Subthree.Labels
