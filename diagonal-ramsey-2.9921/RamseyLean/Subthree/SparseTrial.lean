import Subthree.SignalTest

/-! The sparse law for a cutoff δ. The constants are uniform in the
power N, the number of labels and the vertex sets. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}
variable {N : ℝ}

def sparseTrial (hN : 1 ≤ N) (hδ : 0 < δ) (hd : δ ≤ 1) : Trial where
  p := δ^2/(2*N)
  pos := by positivity
  half := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hN,hδ,hd]

lemma sparse_row (hN : 1 ≤ N) (hδ : 0 < δ) (hd : δ ≤ 1) (ha : 1 ≤ a) (x : ℝ) :
    (2/(a*δ^2)*x) * (sparseTrial hN hδ hd).p = (a*N)⁻¹ * x := by
  simp only [sparseTrial]
  field_simp

omit [Fintype W] in
lemma sparse_sum (hN : 1 ≤ N) (hδ : 0 < δ) (hd : δ ≤ 1) (ha : 1 ≤ a)
    (ht : ∀ i, ∑ l, f i l ≤ a*N) (i : W) :
    ∑ l, 2/(a*δ^2)*f i l * (sparseTrial hN hδ hd).p ≤ 1 := by
  simp only [sparse_row hN hδ hd ha,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ht i) (by positivity : 0 ≤ (a*N)⁻¹)).trans_eq
    (inv_mul_cancel₀ (by positivity))

omit [Fintype W] [Fintype I] in
lemma sparse_box (hδ : 0 < δ) (ha : 1 ≤ a) (hf : ∀ i l, f i l ≤ 1) (i : W) (l : I) :
    2/(a*δ^2)*f i l ≤ 2/δ^2 := by
  apply (mul_le_of_le_one_right (by positivity : 0 ≤ 2/(a*δ^2)) (hf i l)).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (le_mul_of_one_le_left (sq_nonneg δ) ha)

lemma sparse_column (hN : 1 ≤ N) (hδ : 0 < δ) (hd : δ ≤ 1) (x : ℝ) :
    2*(sparseTrial hN hδ hd).p*(δ⁻¹*x)^2 = N⁻¹*x^2 := by
  simp only [sparseTrial]
  field_simp

end Subthree.Labels
