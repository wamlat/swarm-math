import Subthree.SampleAutocorrelation

/-! The residual term is controlled solely by the four-cycle average of the test. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

lemma box_nn (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :
    0 ≤ box μ ν T := by
  rw [box,Weights.avg_rows]
  exact ν.mean_nonneg fun _ => ν.mean_nonneg fun _ => sq_nonneg _

lemma bias_bound (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :
    bias μ ν T ≤ √(box μ ν T) := by
  apply Real.le_sqrt_of_sq_le
  rw [bias_eq,box,Weights.avg_rows,Weights.avg_rows]
  exact (Mixed.sq_mean ν _).trans (ν.mean_mono fun y => Mixed.sq_mean ν (auto μ T y))

lemma pairing_bound (μ : Weights W) (hv : Family ν v n m D) (T : W → V → ℝ) :
    (∑ l, pairing μ ν v T l) ≤ √(massBound m D * box μ ν T) := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_right hv.match_square (box_nn μ ν T))
  rw [pairing_sum,box,Weights.avg_rows,Weights.avg_rows,Weights.avg_rows]
  apply squared_mean
  · exact fun _ => ν.mean_nonneg fun _ => sq_nonneg _
  · exact fun _ => ν.mean_nonneg fun _ => sq_nonneg _
  exact fun y => Variation.cs ν (matchesAt v v y) (auto μ T y)

def biasFee (m : ℕ) (D x : ℝ) :=
  (1+2*m) * √x + (2/D^2)*√(massBound m D * x)

lemma bias_control (μ : Weights W) (hv : Family ν v n m D) (T : W → V → ℝ) :
    combined μ n (columns hv) T ≤ biasFee m D (box μ ν T) :=
  (combined_bound μ hv T).trans (add_le_add
    (mul_le_mul_of_nonneg_left (bias_bound μ ν T) (by positivity))
    (mul_le_mul_of_nonneg_left (pairing_bound μ hv T) (by positivity)))

end Subthree.Labels.Samples
