import Subthree.CoinEntropy

/-! Rewrite the Bernoulli statistic as a pairing against the
negative adjoint. Only centering in the full product law is needed. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

def signal (μ : Weights W) (L : W → V → ℝ) (f : W → I → ℝ) (y : V) (l : I) :=
  -μ.mean (fun i => L i y * f i l)

lemma center_flip (h : μ.mean (fun i => ν.mean (L i)) = 0) :
    ν.mean (fun y => μ.mean (Weighted.flip L y)) = 0 :=
  (μ.mean_comm ν L).symm.trans h

lemma paired {q : V → I → ℝ} (hc : μ.mean (fun i => ν.mean (L i)) = 0)
    (f : W → I → ℝ) :
    μ.mean (fun i => ν.mean (fun y => L i y * (1 - ∑ l, f i l * q y l))) =
      ν.mean (fun y => ∑ l, signal μ L f y l * q y l) := by
  rw [μ.mean_comm ν (fun i y => L i y * (1 - ∑ l, f i l * q y l))]
  have e (y : V) : μ.mean (fun i => L i y * (1 - ∑ l, f i l * q y l)) =
      μ.mean (Weighted.flip L y) + ∑ l, signal μ L f y l * q y l := by
    simp only [signal,mul_sub,mul_one,mul_sum,← mul_assoc,
      Weights.mean_sub,mean_fin,Weights.mean_right,neg_mul,sum_neg_distrib]
    rw [sub_eq_add_neg]
    rfl
  simp_rw [e]
  rw [Weights.mean_add,center_flip hc,zero_add]

end Subthree.Labels
