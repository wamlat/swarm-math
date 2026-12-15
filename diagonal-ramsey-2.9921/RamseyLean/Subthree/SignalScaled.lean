import Subthree.SignalScore

/-! Two independent rows see an asymptotically nonnegative score on matching labels. Each label may keep its own set of columns. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins Filter
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a : V → I → ℝ} {b B δ C D : ℝ} {n k m : ℕ}

open Frob

theorem TransferTest.score {s : ℝ} (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D)
    (ha : ∀ y l, a y l ∈ Set.Icc (0:ℝ) 1) (hs : n / s ∈ Set.Icc (0:ℝ) 1) :
    -signCost n k m b B C D ≤ (Wick.squared μ).mean (fun w => ∑ l,
      f w.1 l * g w.2 l * columnScore ν L a s l w.1 w.2) := by
  rw [score_identity]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hf.power.ne'
  have hi := mul_le_mul_of_nonneg_left (h.masked hf hg ha) hs.1
  rw [← mul_assoc,div_mul_eq_mul_div _ _ (n:ℝ)⁻¹,mul_inv_cancel₀ hn,one_div] at hi
  exact (le_mul_of_le_one_left (neg_nonpos.mpr (signCost_nn ..)) hs.2).trans hi

theorem TransferTest.match_score {s : ℝ} (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D) (hs : n / s ∈ Set.Icc (0:ℝ) 1) :
    -signCost n k m b B C D ≤ (Wick.squared μ).mean (fun w =>
      matchesAt f g w.1 w.2 * Weighted.gram ν L s w.1 w.2) := by
  simpa only [matchesAt,sum_mul,columnScore,Weighted.gram_eq,one_mul] using
    h.score (a := fun _ _ => 1) hf hg (fun _ _ => ⟨zero_le_one,le_rfl⟩) hs

end Subthree.Labels
