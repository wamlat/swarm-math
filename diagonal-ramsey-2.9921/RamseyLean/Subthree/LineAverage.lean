import Subthree.LineBound

/-! Dropping messages with a null slot leaves precisely the product of list entries for each input word. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

lemma prediction_mean (w : (Fin (d+1) → L) → ℝ) (hf : Family μ u n k C) (x : W) (l : L) :
    (draws d (readLabel hf x)).mean (prediction w l) =
      (∑ b, monomial u b x * w (Observe.cons l b)) / capacity n k ^ d := by
  let e (b : Fin d → L) := some ∘ b
  unfold Weights.mean
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro a _ ha
    have he : ¬∃ b, some ∘ b = a := fun ⟨b,hb⟩ => ha (mem_image.mpr ⟨b,mem_univ b,hb⟩)
    rw [prediction_null w l he,mul_zero]),sum_image (show Function.Injective e from
      record_inj).injOn,sum_div]
  simp only [e,prediction_hit,read_product,div_mul_eq_mul_div]

def forecast (w : (Fin (d+1) → L) → ℝ) (y : Fin d → Fin t → Option L) (l : L) :=
  min 1 (∑ q, prediction w l (pick y q))

lemma Lines.forecast_pos (h : Lines w) (y : Fin d → Fin t → Option L) (l : L) :
    0 ≤ forecast w y l := le_min zero_le_one (sum_nonneg fun _ _ => h.prediction_pos l _)

lemma Lines.forecast_size (h : Lines w) (y : Fin d → Fin t → Option L) :
    ∑ l, forecast w y l ≤ (↑t:ℝ)^d := by
  apply (sum_le_sum (s := univ) fun l _ =>
    min_le_right 1 (∑ q, prediction w l (pick y q))).trans
  rw [sum_comm]
  simpa using (sum_le_sum (s := univ) fun q _ => h.prediction_sum (pick y q))

end Subthree.Labels
