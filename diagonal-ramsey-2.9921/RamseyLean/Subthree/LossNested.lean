import Subthree.LossCross

/-! The increase in the weighted second moment dominates the second moment of the difference between nested masks. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

omit [Fintype W] in
lemma loss_sub (ν : Weights V) (L : W → V → ℝ) (r : ℝ) {S T : Finset V}
    (h : S ⊆ T) (i j : W) :
    masked ν L r T i j - masked ν L r S i j = masked ν L r (T \ S) i j := by
  rw [masked,masked,masked,← sub_div,sum_sdiff_eq_sub h]

omit [Fintype W] in
lemma loss_full (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (i j : W) :
    masked ν L r univ i j = Weighted.gram ν L r i j := by
  simp only [masked,Weighted.gram_eq,Weights.mean,mul_assoc]

lemma loss_nested (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (h : W → ℝ)
    (r : ℝ) {S T : Finset V} (he : S ⊆ T) :
    (Wick.squared μ).mean (fun w => h w.1 * h w.2 *
      (masked ν L r T w.1 w.2 - masked ν L r S w.1 w.2)^2) ≤
    (Wick.squared μ).mean (fun w => h w.1 * h w.2 * masked ν L r T w.1 w.2 ^ 2) -
      (Wick.squared μ).mean (fun w => h w.1 * h w.2 * masked ν L r S w.1 w.2 ^ 2) := by
  have hn := loss_cross μ ν L h r S (T \ S)
  rw [le_sub_iff_add_le,← sub_nonneg,← Weights.mean_add,← Weights.mean_sub]
  apply (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn).trans_eq
  rw [← Weights.mean_scale]
  congr 1
  funext w
  rw [← loss_sub ν L r he]
  ring

end Subthree.Labels
