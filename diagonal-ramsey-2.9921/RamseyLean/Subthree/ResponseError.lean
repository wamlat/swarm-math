import Subthree.OutputList

/-! The cutoff loses at most the small signals plus four times the
squared Frobenius error from the spectral truncation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}
variable {δ M : ℝ}

lemma window_energy (ν : Weights V) (q r : V → I → ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hq : ∀ y l, q y l ≤ M) :
    ‖rows ν q - M • rows ν (output δ M r)‖^2 ≤
      ν.mean (fun y => ∑ l, if q y l ≤ 2*δ then q y l ^ 2 else 0) +
        4 * ‖rows ν q - rows ν r‖^2 := by
  have he : ‖rows ν q - rows ν r‖^2 =
      ν.mean (fun y => ∑ l, (q y l - r y l)^2) := by
    simpa only [one_smul,one_mul] using energy_diff ν q r 1
  rw [he,energy_diff]
  simp only [output,mul_div_cancel₀ _ hM.ne',← Weights.mean_scale,← Weights.mean_add,
    mul_sum,← sum_add_distrib]
  exact ν.mean_mono fun y => sum_le_sum fun l _ => window_error hδ (hq y l) (r y l)

lemma response_distance (hr : Weighted.Op μ ν R B) (hb : 0 < B) (f : W → I → ℝ)
    (X : Matrix W I ℝ) :
    ‖rows ν (signal μ R f) - rows ν (response μ R X)‖^2 ≤
      B * ‖X - rows μ f‖^2 := by
  rw [← response_rows,response_matrix,response_matrix,neg_sub_neg,← Matrix.mul_sub]
  have hop : Op (encode μ ν R)ᵀ (√B) :=
    Op.transpose (encode_op hr hb.le) (by positivity)
  apply (pow_le_pow_left₀ (norm_nonneg _) (hop _) 2).trans_eq
  rw [mul_pow,Real.sq_sqrt hb.le]

end Subthree.Frob
