import Subthree.ClusterMatches

/-! Independent row sampling gives the exact two-position joint probability and a uniform single-position bound. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

lemma score_mean (hf : Family μ u n k C) (hg : Family μ v n m D) (l : L) :
    (Wick.squared μ).mean (fun w => score u v w l) ≤ C*D/(n:ℝ)^2 := by
  rw [Wick.squared_mean μ (fun x y => score u v (x,y) l),Weights.avg_rows]
  simp only [score,Weights.mean_scale,Weights.mean_right]
  rw [sq,← div_mul_div_comm]
  have hd := hf.constant
  exact mul_le_mul (hf.rare _) (hg.rare _) (μ.mean_nonneg fun _ => hg.nonneg _ _) (by positivity)

omit [Fintype L] in
lemma pair_mean {P : L → L → Prop} {l q : L} (hn : 0 < n) (μ : Weights W)
    (u v : W → L → ℝ) (hp : P l q) :
    (Wick.squared μ).mean (fun w => pairLoss u v P w l q) =
      joint μ n u u l q * joint μ n v v l q / (n:ℝ)^2 := by
  rw [Wick.squared_mean μ (fun x y => pairLoss u v P (x,y) l q),Weights.avg_rows]
  simp only [pairLoss,ite_eq_left hp,score,mul_mul_mul_comm (u _ l) (v _ l) (u _ q) (v _ q),
    Weights.mean_scale,Weights.mean_right,joint]
  field_simp

omit [Fintype L] in
lemma pair_off {P : L → L → Prop} {l q : L} (μ : Weights W)
    (u v : W → L → ℝ) (hp : ¬P l q) :
    (Wick.squared μ).mean (fun w => pairLoss u v P w l q) = 0 := by
  simp [pairLoss,hp,Weights.mean_const]

end Subthree.Labels
