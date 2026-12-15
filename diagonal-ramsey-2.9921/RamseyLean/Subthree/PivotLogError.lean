import Subthree.SelectThreeErrors

/-! Transfer an approximation to the unnormalized entropy to the normalized logarithmic cost. -/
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

lemma Penalty.log_error (hf : Eighth ν f) (hp : ∀ᶠ i in U, ∀ y, 0 ≤ f i y)
    (ht : Tendsto (fun i => (ν i).mean (fun y =>
      score (ν i) (n i) (ξ i) y * f i y)) U (𝓝 0))
    (hz : Tendsto (fun i => (ν i).mean (f i) - 1) U (𝓝 0))
    {G : ℕ → ℝ} (he : Tendsto (fun i => rowCost (ν i) (f i) - G i) U (𝓝 0)) :
    Tendsto (fun i => logCost (ν i) (r i) (ξ i) (f i) - u * G i) U (𝓝 0) := by
  have hm := hz.add_const 1
  simp only [sub_add_cancel,zero_add] at hm
  have hc := hf.cost.converges
  have hu := hc.sub he
  simp only [sub_sub_cancel,sub_zero] at hu
  have hl := (h.log_limit hf hp ht hm hc).sub (hu.const_mul u)
  rw [sub_self] at hl
  exact hl

theorem Penalty.in_prob {T : ∀ i, W i → V i → ℝ} {G : ∀ i, W i → ℝ}
    (hf : Bounded (fun i => powerAvg (μ i) (ν i) (T i) 4))
    (hp : ∀ᶠ i in U, ∀ w y, 0 ≤ T i w y)
    (ht : Tendsto (fun i => Weighted.energy (μ i) (fun w => (ν i).mean
      (fun y => score (ν i) (n i) (ξ i) y * T i w y))) U (𝓝 0))
    (hz : Tendsto (fun i => Weighted.energy (μ i) (fun w => (ν i).mean (T i w) - 1))
      U (𝓝 0))
    (he : Tendsto (fun i => Weighted.energy (μ i) (fun w => rowCost (ν i) (T i w) - G i w))
      U (𝓝 0)) :
    Cells.InProb μ (fun i w => logCost (ν i) (r i) (ξ i) (T i w) - u * G i w) := by
  unfold powerAvg at hf
  apply Cells.InProb.of_three (μ := μ) (q := fun i w => (ν i).mean fun y => (T i w y)^(2*4))
    (fun i w => (ν i).mean_nonneg fun y => (even_two_mul 4).pow_nonneg (T i w y)) hf ht hz he
  intro w hw hs hm hc
  exact h.log_error (f := fun i => T i (w i)) (G := fun i => G i (w i)) hw
    (hp.mono fun i hi => hi (w i)) hs hm hc


end Pivot

end Residual

end Subthree.Frob
