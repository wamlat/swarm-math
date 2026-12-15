import Subthree.SamplePosterior

/-! Bound the truncated correlation by the average squared empirical mean of the test. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def truncated (μ : Weights W) (u : W → L → ℝ) (n t : ℕ) (c : L → Column ν)
    (T : W → V → ℝ) :=
  (draws t ν).mean fun Y => density n c Y *
    μ.mean fun x => posterior u n c Y x * estimate (T x) Y

def testing (μ : Weights W) (n t : ℕ) (c : L → Column ν) (T : W → V → ℝ) :=
  (draws t ν).mean fun Y => density n c Y * μ.mean fun x => estimate (T x) Y ^ 2

lemma testing_nn (μ : Weights W) (n t : ℕ) (c : L → Column ν) (T : W → V → ℝ) :
    0 ≤ testing μ n t c T := Weights.mean_nonneg _ fun Y =>
  mul_nonneg (zero_le_one.trans (density_one n c Y))
    (μ.mean_nonneg fun _ => sq_nonneg _)

lemma truncated_bound (hf : Family μ u n k C) (t : ℕ) (c : L → Column ν) (T : W → V → ℝ) :
    truncated μ u n t c T ^ 2 ≤ (1+k) * fee C * testing μ n t c T := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (density_mean hf c t) (fee_nn C)) (testing_nn μ n t c T))
  rw [← Weights.mean_right]
  apply squared_mean
  · exact fun Y => mul_nonneg (zero_le_one.trans (density_one _ _ Y)) (fee_nn C)
  · exact fun Y => mul_nonneg (zero_le_one.trans (density_one _ _ Y))
      (μ.mean_nonneg fun _ => sq_nonneg _)
  intro Y
  rw [mul_pow,mul_mul_mul_comm (density n c Y) (fee C),← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Variation.cs μ (posterior u n c Y) (fun x => estimate (T x) Y)).trans
    (mul_le_mul_of_nonneg_right (posterior_moment hf c Y)
      (μ.mean_nonneg fun _ => sq_nonneg _))

end Subthree.Labels.Samples
