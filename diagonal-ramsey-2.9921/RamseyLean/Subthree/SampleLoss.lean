import Subthree.SampleRemainder

/-! Rarity on the first row converts the discarded likelihood to an average over the columns. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

lemma missing_row (hf : Family μ u n k C) (c : L → Column ν)
    (hT : ∀ x y, |T x y| ≤ B) (hB : 0 ≤ B) (ht : 0 < t) (Y : Fin t → V) :
    |μ.mean (fun x => ((∑ l, (c l).loss n Y * u x l) / n) * estimate (T x) Y)| ≤
      C*B * blend n (fun l => (c l).loss n Y) := by
  have hn := hf.power
  apply (absolute μ _).trans
  have he (x : W) : 0 ≤ (∑ l, (c l).loss n Y * u x l) / n :=
    div_nonneg (sum_nonneg fun l _ => mul_nonneg ((c l).loss_nn _ _) (hf.nonneg _ _))
      (Nat.cast_nonneg _)
  apply le_trans (b := μ.mean fun x => ((∑ l, (c l).loss n Y * u x l) / n) * B)
  · apply Weights.mean_mono
    intro x
    rw [abs_mul,abs_of_nonneg (he x)]
    exact mul_le_mul_of_nonneg_left (estimate_bound (hT x) ht Y) (he x)
  simp only [div_eq_mul_inv,Weights.mean_right,mean_fin,Weights.mean_scale]
  have hh := sum_le_sum (s := univ) fun l _ =>
    mul_le_mul_of_nonneg_left (hf.rare l) ((c l).loss_nn n Y)
  rw [← sum_mul] at hh
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)⁻¹)) hB).trans
  unfold blend
  apply le_of_eq
  ring

lemma missing_bound (hf : Family μ u n k C) (c : L → Column ν)
    (hT : ∀ x y, |T x y| ≤ B) (hB : 0 ≤ B) (ht : 0 < t) (hm : 0 < M) (hn : M^t ≤ n) :
    |missing μ u n t c T| ≤ C*B * (t * blend n (fun l => ν.mean fun y => (c l).h y ^ 2) / M) := by
  apply (absolute _ _).trans
  apply ((draws t ν).mean_mono (missing_row hf c hT hB ht)).trans
  rw [Weights.mean_scale,mean_blend _ _ (fun Y l => (c l).loss n Y)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hf.constant.le hB)
  rw [le_div_iff₀ hm,← blend_scale,mul_comm (t:ℝ),← blend_scale]
  exact blend_le _ fun l => ((c l).loss_mean hm hn).trans_eq (mul_comm _ _)

end Subthree.Labels.Samples
