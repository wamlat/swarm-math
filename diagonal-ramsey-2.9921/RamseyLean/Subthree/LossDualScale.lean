import Subthree.LossDualMask

/-! The linear column scale cancels with the two inverse powers from the mass and overlap normalization. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma FactorBound.loss (h : FactorBound μ f g K d) (hc : 0 < C)
    (hn : 0 < (n:ℝ)) (hr : (n:ℝ) ≤ r)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (hl : ∀ i y, |L i y| ≤ C * n)
    (hD : 0 ≤ D) (ha : ∀ l, ES.mass ν (a l) * n ≤ D) :
    |onHits μ f g (fun l i j => K l i j * removed ν L r a l i j)| ≤
      D * C^2 * d := by
  have hu := h.masked_sum (mul_pos hc hn) (hn.trans_le hr) hf hg hl
    (div_nonneg hD hn.le) (fun l => (le_div_iff₀ hn).mpr (ha l))
  have hd : 0 ≤ d := (abs_nonneg _).trans
    (h (fun _ _ => 0) (fun _ _ => 0) (by simpa only [abs_zero] using hf)
      (by simpa only [abs_zero] using hg))
  apply hu.trans
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (div_nonneg hD hn.le) hn hr) (mul_nonneg hd (sq_nonneg _))).trans_eq
  field_simp

end Subthree.Labels
