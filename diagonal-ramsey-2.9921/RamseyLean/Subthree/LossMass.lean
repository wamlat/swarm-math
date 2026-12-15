import Subthree.LossCut

/-! For each position the mass removed is bounded by a threshold-dependent constant divided by the graph power. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

omit [DecidableEq V] in
lemma TransferTest.high_mass (h : TransferTest μ ν L b B) (hg : Family μ g n m D)
    (hd : 0 < δ) (l : I) :
    ES.mass ν (highColumns μ L g δ l) * (n:ℝ) ≤ B*D/δ^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hg.power
  have hi := (signal_column h.transpose.op h.bound.le hg.nonneg hg.one l).trans
    (mul_le_mul_of_nonneg_left (hg.rare l) h.bound.le)
  have ht : δ^2 * ES.mass ν (highColumns μ L g δ l) ≤ B * (D/n) := by
    apply le_trans _ hi
    rw [ES.mass_mean,← Weights.mean_scale]
    apply Weights.mean_mono
    intro y
    split
    next hy =>
      rw [mul_one]
      exact pow_le_pow_left₀ hd.le ((mem_high ..).mp hy).le _
    rw [mul_zero]
    exact sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  rw [← mul_div_assoc,le_div_iff₀ hn] at ht
  exact le_trans (le_of_eq (by ring)) ht

omit [Fintype W] [DecidableEq V] in
lemma masked_of_mass (hL : ∀ i y, |L i y| ≤ B*n) (hB : 0 ≤ B) (hn : 0 < (n:ℝ))
    (hr : (n:ℝ) ≤ r) {S : Finset V} (hs : ES.mass ν S * (n:ℝ) ≤ C) (i j : W) :
    |masked ν L r S i j| ≤ B^2*C := by
  have hp := hn.trans_le hr
  rw [masked,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ ∑ y ∈ S, ν.mass y * (B*n * (B*n)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun y _ => ?_
      rw [mul_assoc,abs_mul,abs_of_nonneg (ν.nonneg _),abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hL i y) (hL j y) (abs_nonneg _) (by positivity)) (ν.nonneg _)
    _ = B^2*(ES.mass ν S*n)*n := by rw [← sum_mul,ES.mass]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) hr hn.le
      (mul_nonneg (sq_nonneg _) ((mul_nonneg (ES.mass_nn _ _) hn.le).trans hs))

end Subthree.Labels
