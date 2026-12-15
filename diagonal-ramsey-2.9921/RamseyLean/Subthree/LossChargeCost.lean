import Subthree.LossPairTotal

/-! A mean-square approximation to the response bounds the total error charged to all matches. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

lemma charge_cost (hf : Family μ f n k C) (hg : Family μ g n m D)
    (v u : V → I → ℝ) (δ : ℝ) (he : (n:ℝ)⁻¹ * ν.mean
      (fun y => ∑ l, (v y l - u y l)^2) ≤ η) :
    (Wick.squared μ).mean (paid f g (charge ν n δ v u)) ≤ C*D*surcharge δ*η := by
  have hc := hf.constant
  have hd := hg.constant
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  apply (paid_mean hf hg (charge_nn ν n δ v u)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg hc.le hd.le) (surcharge_nn δ)))
  simp only [charge,Weights.mean_scale,← mul_sum,mean_fin]
  apply le_of_eq
  field_simp

end Subthree.Labels
