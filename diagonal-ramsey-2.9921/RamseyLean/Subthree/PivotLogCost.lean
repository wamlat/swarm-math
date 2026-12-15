import Subthree.PivotLogError

/-! Section 31. The exact normalized logarithmic cost of a fixed independent product is asymptotically additive in probability. -/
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

open Observe
variable {k : ℕ} {f : Fin k → ∀ i, W i → V i → ℝ}
  {a₀ b₀ : Fin k → ∀ i, V i → Vec (W i)}

variable (hf : ∀ a, Expansion ν n (fun i => column (μ i) (f a i))
    (fun i => base (μ i)) (a₀ a))
include hf

theorem log_cost {r ξ : ℕ → ℝ} {u : ℝ} (h : Penalty ν n r ξ u)
    (hp : ∀ a, Powers μ ν (f a)) (hn : ∀ᶠ i in U, ∀ a w y, 0 ≤ f a i w y) :
    Cells.InProb (fun i => draws k (μ i)) (fun i w =>
      logCost (ν i) (r i) (ξ i) (product (fun a => f a i) w) -
        u * ∑ a, rowCost (ν i) (f a i (w a))) := by
  refine h.in_prob (μ := fun i => draws k (μ i))
    (T := fun i => product fun a => f a i)
    (G := fun i w => ∑ a, rowCost (ν i) (f a i (w a)))
    (product_powers hp 4) ?_ ?_ (joint_mass hf h.grows) (additive hf hp h.grows)
  · filter_upwards [hn] with i hi w y
    exact prod_nonneg fun a _ => hi a (w a) y
  exact joint_score hf h.grows h.bound (fun i => score_centered _ _ (h.nonneg i))


end Pivot

end Residual

end Subthree.Frob
