import Subthree.PositiveAdjoint

/-! The adjoint operator controls the total response energy. The
entropy test gives a sharper bound for the negative responses. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

omit [Fintype I] in
lemma signal_column (hop : Op ν μ (Weighted.flip L) B) (hB : 0 ≤ B)
    (hf : ∀ i l, 0 ≤ f i l) (ho : ∀ i l, f i l ≤ 1) (l : I) :
    ν.mean (fun y => signal μ L f y l ^ 2) ≤ B * μ.mean (fun i => f i l) := by
  simp only [signal,neg_sq]
  apply (hop (fun i => f i l)).trans
  exact mul_le_mul_of_nonneg_left (μ.mean_mono fun i =>
    by simpa only [sq] using mul_le_of_le_one_right (hf i l) (ho i l)) hB

lemma signal_energy (hop : Op ν μ (Weighted.flip L) B) (hB : 0 ≤ B)
    (hf : Family μ f n k C) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, signal μ L f y l ^ 2) ≤ B*k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  rw [inv_mul_le_iff₀ hn,mean_fin]
  apply (sum_le_sum (s := univ) (fun l _ =>
    signal_column hop hB hf.nonneg hf.one l)).trans
  rw [← mul_sum,← mean_fin μ univ f]
  have he := μ.mean_le hf.length
  push_cast at he
  exact (mul_le_mul_of_nonneg_left he hB).trans_eq (by ring)

lemma signal_negative (h : ProductBound μ ν L b) (hf : Family μ f n k C) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, max (-signal μ L f y l) 0 ^ 2) ≤
      (n:ℝ)⁻¹ * (k * negCost b C n) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hf.power
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mean_fin]
  have he (l : I) : ν.mean (fun y => max (-signal μ L f y l) 0 ^ 2) ≤
      negCost b C n / (n:ℝ)^2 := by
    simp only [signal,neg_neg]
    exact h.adjoint_positive (fun i => hf.nonneg i l) (fun i => hf.one i l) hn (hf.rare l)
  apply (sum_le_sum (s := univ) (fun l _ => he l)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card I:ℝ) ≤ (k:ℝ)*n^2 := by exact_mod_cast hf.size
  apply (mul_le_mul_of_nonneg_right hc (div_nonneg (negCost_nn _ _ _) (sq_nonneg _))).trans_eq
  field_simp

end Subthree.Labels
