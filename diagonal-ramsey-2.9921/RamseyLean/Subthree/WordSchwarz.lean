import Subthree.WordError

/-! Cauchy–Schwarz controls the rectangle test against any fixed word family. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma word_pairing {S : Finset (Fin d → L)} {g : V → ℝ} (hg : Family ν v n m D)
    (hb : ∀ y, |g y| ≤ 1) {e : (Fin d → L) → ℝ}
    (he : ∑ a ∈ S, e a ^ 2 ≤ H) :
    |∑ a ∈ S, e a * tested ν v g a| ≤ √(H * momentCap m d D) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have hm : ∑ a ∈ S, tested ν v g a ^ 2 ≤ massOf ν v S := by
    exact sum_le_sum fun a _ => (sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hg.tested_le hb a) _)
  exact mul_le_mul he (hm.trans ((massOf_mono (subset_univ _)).trans (hg.moments d)))
    (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans he)

lemma Family.loss_omitted (hf : Family μ u n k C) (hg : Family ν v n m D)
    {f : W → ℝ} (h : ∀ x, |f x| ≤ 1) {g : V → ℝ} (h' : ∀ y, |g y| ≤ 1)
    (G : L → L → Prop) (d : ℕ) :
    |Samples.corr μ ν (selectCount u v (omitted G d)) f g| ≤
      √(massOf μ u (omitted G d) * momentCap m d D) := by
  rw [test_formula]
  exact word_pairing hg h' (sum_le_sum fun a _ =>
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hf.tested_le h a) _))

end Subthree.Labels
