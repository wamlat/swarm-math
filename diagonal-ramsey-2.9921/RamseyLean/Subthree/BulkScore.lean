import Subthree.BulkSignal

/-! Combine pointwise approximation errors against bounded row and column multipliers. Only supported entries need an estimate. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

def avg (σ : Weights W) (ν : Weights V) (E : W → V → ℝ) :=
  σ.mean (fun i => ν.mean (E i))

lemma score_avg (σ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (f : W → ℝ) (g : V → ℝ) (X : W → V → ℝ) :
    score σ ν L f g X =
      avg σ ν (fun i y => g y * (f i * (L i y * (X i y)^2))) := by
  unfold avg score
  simp_rw [← Weights.mean_scale σ]
  exact ν.mean_comm σ _

theorem score_gap (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ i y, |L i y| ≤ b) (hb : 0 ≤ b)
    (he : ∀ i y, 0 ≤ E i y)
    (h : ∀ i, 0 < σ.mass i → ∀ y, 0 < g y → |(Y i y)^2 - (X i y)^2| ≤ E i y) :
    score σ ν L f g Y - score σ ν L f g X ≤ b*avg σ ν E := by
  rw [score_avg,score_avg,avg,avg,avg,← Weights.mean_sub,← Weights.mean_scale]
  apply σ.mean_except
  intro i hi
  rw [← Weights.mean_sub,← Weights.mean_scale]
  apply ν.mean_mono
  intro y
  rcases (hg y).1.eq_or_lt with hgy|hgy
  · rw [← hgy,zero_mul,zero_mul,sub_zero]
    exact mul_nonneg hb (he i y)
  rw [← mul_sub,← mul_sub,← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hgy,abs_of_nonneg (hf i).1]
  have hf0 := (hf i).1
  apply (mul_le_of_le_one_left (by positivity) (hg y).2).trans
  apply (mul_le_of_le_one_left (by positivity) (hf i).2).trans
  exact mul_le_mul (hl i y) (h i hi y hgy) (abs_nonneg _) hb


end Bulk

end Subthree
