import Subthree.SignalLoss

/-! A uniform lower bound on a masked pairing of two signals. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins Filter
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a : V → I → ℝ} {b B δ C D : ℝ} {n k m : ℕ}

theorem TransferTest.masked (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D)
    (ha : ∀ y l, a y l ∈ Set.Icc (0:ℝ) 1) :
    -signCost n k m b B C D ≤ (n:ℝ)⁻¹ * ν.mean (fun y =>
      ∑ l, a y l * (signal μ L f y l * signal μ L g y l)) := by
  have hx := signal_energy h.transpose.op h.bound.le hf
  have hy := signal_energy h.transpose.op h.bound.le hg
  have hz := ν.mean_mono (fun y => sum_le_sum (s := univ)
    (fun l _ => masked_loss (ha y l) (signal μ L f y l) (signal μ L g y l)))
  simp only [sum_add_distrib,Weights.mean_add,sum_neg_distrib] at hz
  have hn (u : V → ℝ) : ν.mean (fun y => -u y) = -ν.mean u := by
    simp only [Weights.mean,mul_neg,sum_neg_distrib]
  rw [hn] at hz
  rw [neg_le]
  rw [← mul_neg]
  apply (mul_le_mul_of_nonneg_left hz (by positivity)).trans
  rw [mul_add]
  exact add_le_add (response_cs ν n (fun y l => max (-signal μ L f y l) 0)
    (fun y l => |signal μ L g y l|) (signal_negative h.product hf)
    (by simpa only [sq_abs] using hy))
    (response_cs ν n (fun y l => |signal μ L f y l|)
      (fun y l => max (-signal μ L g y l) 0)
      (by simpa only [sq_abs] using hx) (signal_negative h.product hg))

end Subthree.Labels
