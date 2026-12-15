import Subthree.LossRetained

/-! The sharp signal estimate gives a vanishing upper bound for the score that remains on matched positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

lemma TransferTest.retain_upper (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hr : n/r ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hd : δ ≤ 1) :
    onHits μ f g (remainingScore ν L r (highColumns μ L g δ)) ≤
      |sharpCost n k m b B C D δ| := by
  rw [remaining_column,onHits,score_identity]
  have he (y : V) (l : I) :
      keepWeight (highColumns μ L g δ) y l * (signal μ L f y l * signal μ L g y l) =
      signal μ L f y l * (if signal μ L g y l ≤ δ then signal μ L g y l else 0) := by
    simp only [keepWeight,mem_high]
    by_cases hz : δ < signal μ L g y l
    · rw [ite_eq_left hz,ite_eq_right (not_le.mpr hz),zero_mul,mul_zero]
    rw [ite_eq_right hz,ite_eq_left (not_lt.mp hz),one_mul]
  simp_rw [he]
  have ht := mul_le_mul_of_nonneg_left ((h.sharp hf hg hδ hd).trans (le_abs_self _)) hr.1
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hf.power.ne'
  rw [← mul_assoc,div_mul_eq_mul_div _ _ (n:ℝ)⁻¹,mul_inv_cancel₀ hn,one_div] at ht
  exact ht.trans (mul_le_of_le_one_left (abs_nonneg _) hr.2)

end Subthree.Labels
