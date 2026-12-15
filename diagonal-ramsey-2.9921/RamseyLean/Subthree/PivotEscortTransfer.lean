import Subthree.PivotPenalty

/-! The escort has the same limiting expectations for tests bounded in mean square. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

open Ent Tails
variable {r ξ : ℕ → ℝ} {u : ℝ} {f g : ∀ i, V i → ℝ}

variable (h : Penalty ν n r ξ u)
include h

lemma Penalty.score_bounded (hg : Bounded fun i => Weighted.energy (ν i) (g i)) :
    Bounded fun i => (ν i).mean fun y => score (ν i) (n i) (ξ i) y * g i y := by
  obtain ⟨D,hD⟩ := h.bound.mul hg
  refine ⟨√D,?_⟩
  filter_upwards [hD] with i hi
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Variation.cs _ _ _).trans ((le_abs_self _).trans hi)

lemma Penalty.transfer (hg : Bounded fun i => Weighted.energy (ν i) (g i)) :
    Tendsto (fun i => ((ν i).escort (1+ξ i)).mean (g i) - (ν i).mean (g i)) U (𝓝 0) := by
  apply ((h.score_bounded hg).converges.div_atTop h.real_grows).congr
  intro i
  rw [score_integral _ _ (h.nonneg i),mul_div_cancel_left₀ _ (h.power i).ne']

lemma Penalty.shift (ht : Tendsto (fun i => (ν i).mean
      (fun y => score (ν i) (n i) (ξ i) y * f i y)) U (𝓝 0)) :
    Tendsto (fun i => r i * (((ν i).escort (1+ξ i)).mean (f i) - (ν i).mean (f i)))
      U (𝓝 0) := by
  have he := h.fraction.mul ht
  rw [mul_zero] at he
  apply he.congr
  intro i
  rw [score_integral _ _ (h.nonneg i),← mul_assoc,div_mul_cancel₀ _ (h.power i).ne']


end Pivot

end Residual

end Subthree.Frob
