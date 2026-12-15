import Subthree.SparseTrial

/-! Positive part of the transfer estimate, against every nonnegative
column array bounded by δ. No moment hypotheses on subsets are needed. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}
variable {N : ℝ}

theorem signal_sparse (h : ProductBound μ ν L b) (hc : μ.mean (fun i => ν.mean (L i)) = 0)
    (hN : 1 ≤ N) (ha : 1 ≤ a) (hf : ∀ i l, 0 ≤ f i l) (ho : ∀ i l, f i l ≤ 1)
    (ht : ∀ i, ∑ l, f i l ≤ a*N) (hδ : 0 < δ) (hd : δ ≤ 1)
    (h0 : ∀ y l, 0 ≤ d y l) (h1 : ∀ y l, d y l ≤ δ) :
    N⁻¹ * ν.mean (fun y => ∑ l, signal μ L f y l * d y l) ≤
      a*δ*(b*(2+log (1+2/δ^2) + N⁻¹*ν.mean (fun y => ∑ l, d y l ^ 2))) := by
  have he := signal_test (sparseTrial hN hδ hd) h hc
    (f := fun i l => 2/(a*δ^2)*f i l) (d := fun y l => δ⁻¹*d y l)
    (fun i l => mul_nonneg (by positivity) (hf i l)) (sparse_sum hN hδ hd ha ht)
    (by positivity : 0 ≤ 2/δ^2) (sparse_box hδ ha ho)
    (fun y l => mul_nonneg (by positivity) (h0 y l))
    (fun y l => (inv_mul_le_iff₀ hδ).mpr (by rw [mul_one]; exact h1 y l))
  have hv (x y : ℝ) : (a*N)⁻¹ * x * (δ⁻¹ * y) = ((a*N)⁻¹ * δ⁻¹) * (x*y) := by ring
  simp only [sparse_row hN hδ hd ha,signal_scale,hv,sparse_column hN hδ hd,
    ← mul_sum,Weights.mean_scale] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*δ))
  exact le_of_eq (by field_simp)

end Subthree.Labels
