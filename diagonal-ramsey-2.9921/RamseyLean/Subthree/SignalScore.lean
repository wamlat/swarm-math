import Subthree.SignalMasked

/-! Exchange the two row averages with the column average for each label. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins Filter
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a : V → I → ℝ} {b B δ C D : ℝ} {n k m : ℕ}

open Frob

def columnScore (ν : Weights V) (L : W → V → ℝ) (a : V → I → ℝ)
    (s : ℝ) (l : I) (u v : W) : ℝ :=
  ν.mean (fun y => a y l * (L u y * L v y)) / s

lemma score_identity (μ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (f g : W → I → ℝ) (a : V → I → ℝ) (s : ℝ) :
    (Wick.squared μ).mean (fun w => ∑ l, f w.1 l * g w.2 l *
      columnScore ν L a s l w.1 w.2) =
    s⁻¹ * ν.mean (fun y => ∑ l, a y l * (signal μ L f y l * signal μ L g y l)) := by
  rw [mean_fin,mean_fin,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have he (w : W × W) : f w.1 l * g w.2 l * columnScore ν L a s l w.1 w.2 =
      s⁻¹ * ν.mean (fun y => a y l * ((L w.1 y * f w.1 l) * (L w.2 y * g w.2 l))) := by
    unfold columnScore
    rw [← inv_mul_eq_div,mul_left_comm,← Weights.mean_scale]
    congr 2
    funext y
    ring
  simp_rw [he]
  rw [Weights.mean_scale,Weights.mean_comm]
  congr 2
  funext y
  rw [Weights.mean_scale,Wick.squared_mean μ (fun u v =>
    (L u y * f u l) * (L v y * g v l)),Weights.avg_rows]
  simp only [signal,neg_mul,mul_neg,neg_neg,Weights.mean_scale,Weights.mean_right]

end Subthree.Labels
